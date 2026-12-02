#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""work/check_claims.py — «нет открытых PR» + «нет заявок Palomar» по кандидатам.

Источники (свежие, скачанные этим же прогоном):
  * work/research/prs_open_all.json — ВСЕ открытые PR google-deepmind/formal-conjectures
    (страницы /pulls?state=open, отдаёт title+body, поэтому поиск локальный и бесплатный);
  * work/research/palomar_recent.json + palomar_*.json — снимок реестра Palomar
    (свежая выгрузка + вчерашний дамп; если живая выгрузка не прошла — честно пишем stale).

Для каждого кандидата задаём ключи: имя теоремы, номер WOWII/TxGraffiti, название задачи,
несколько regex-ов. Вывод: work/tmp/claims.json + таблица.
"""
from __future__ import annotations

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "research")
OUT = os.path.join(HERE, "tmp", "claims.json")

# key -> (человеческое имя, [regex по PR title/body], [regex по Palomar])
TARGETS = {
    "vizing":        ("Vizing (domination, G□H)",
                      [r"viz[íi]ng", r"domination.{0,40}product", r"product.{0,30}domination"],
                      [r"viz[íi]ng", r"domination.{0,60}product"]),
    "wowii84":       ("WOWII #84 (2 rad/delta <= tree)",
                      [r"conjecture\s*#?\s*84\b", r"wowii.{0,10}84"],
                      [r"conjecture\s*#?\s*84\b"]),
    "wowii133":      ("WOWII #133 (path/radius)",
                      [r"conjecture\s*#?\s*133\b"], [r"conjecture\s*#?\s*133\b"]),
    "wowii189":      ("WOWII #189 (even dist -> HP)",
                      [r"conjecture\s*#?\s*189\b"], [r"conjecture\s*#?\s*189\b"]),
    "wowii199":      ("WOWII #199 (tree/kappa -> HP)",
                      [r"conjecture\s*#?\s*199\b"], [r"conjecture\s*#?\s*199\b"]),
    "wowii40":       ("WOWII #40 (f vs p+b)",
                      [r"conjecture\s*#?\s*40\b"], [r"conjecture\s*#?\s*40\b"]),
    "linarb":        ("Linear Arboricity (Akiishima-Harary)",
                      [r"linear\s+arboricity", r"linearArboricity"],
                      [r"linear\s+arboricity", r"arboricity"]),
    "totalcol":      ("Behzad-Vizing total colouring",
                      [r"total\s+colou?ring", r"totalChromatic", r"total\s+chromatic"],
                      [r"total\s+colou?ring", r"total\s+chromatic"]),
    "tuza":          ("Tuza (triangles)",
                      [r"\btuza\b", r"triangle\s+(cover|pack)"], [r"\btuza\b", r"triangle"]),
    "hajos":         ("Hajos (subdivision, k=5,6)",
                      [r"haj[óo]s"], [r"haj[óo]s"]),
    "burning":       ("Burning number <= ceil(sqrt n)",
                      [r"burning\s+number", r"burning"], [r"burning"]),
    "dean":          ("Dean k=5 (цикл кратный 5)",
                      [r"\bdean\b", r"divisible\s+cycle", r"cycle.{0,30}divisible"],
                      [r"dean", r"divisible.{0,30}cycle"]),
    "bondy":         ("Bondy (longest cycles, k-связный)",
                      [r"bondy", r"longest\s+cycle"], [r"bondy"]),
    "alon_tarsi":    ("Alon-Tarsi цикл-покрытие 7/5",
                      [r"alon.{0,3}tarsi", r"cycle\s+cover"], [r"alon.{0,3}tarsi", r"cycle\s+cover"]),
    "pec3":          ("TxGraffiti 3 (i_dom <= sat)",
                      [r"tx_?graffiti.{0,20}3", r"independent\s+domination", r"saturation"],
                      [r"tx\s*graffiti", r"saturation\s+number"]),
    "reed":          ("Reed (2chi <= omega+Delta+2)",
                      [r"\breed\b", r"omega.{0,20}delta.{0,20}chi"], [r"\breed\b"]),
    "ec":           ("Erdos 64: min deg 3 -> цикл длины 2^k",
                      [r"erd[oe]s\s*#?\s*64\b", r"power\s+of\s+2.{0,30}cycle"], [r"erdos\s*64"]),
    "e614":          ("Erdos 614",
                      [r"erd[oe]s\s*#?\s*614"], [r"erdos\s*614"]),
    "e151":          ("Erdos 151",
                      [r"erd[oe]s\s*#?\s*151"], [r"erdos\s*151"]),
    "e802":          ("Erdos 802 (alpha vs avg deg)",
                      [r"erd[oe]s\s*#?\s*802"], [r"erdos\s*802"]),
    "e640":          ("Erdos 640 (высокая хроматика + нечётные циклы)",
                      [r"erd[oe]s\s*#?\s*640"], [r"erdos\s*640"]),
    "e628":          ("Erdos 628",
                      [r"erd[oe]s\s*#?\s*628"], [r"erdos\s*628"]),
    "e583":          ("Erdos 583",
                      [r"erd[oe]s\s*#?\s*583"], [r"erdos\s*583"]),
    "e551":          ("Erdos 551 (Ramsey C_k vs K_n)",
                      [r"erd[oe]s\s*#?\s*551"], [r"erdos\s*551"]),
    "e552":          ("Erdos 552",
                      [r"erd[oe]s\s*#?\s*552"], [r"erdos\s*552"]),
    "e566":          ("Erdos 566",
                      [r"erd[oe]s\s*#?\s*566"], [r"erdos\s*566"]),
    "e568":          ("Erdos 568",
                      [r"erd[oe]s\s*#?\s*568"], [r"erdos\s*568"]),
    "e61":           ("Erdos 61",
                      [r"erd[oe]s\s*#?\s*61\b"], [r"erdos\s*61\b"]),
    "e81":           ("Erdos 81",
                      [r"erd[oe]s\s*#?\s*81\b"], [r"erdos\s*81\b"]),
    "e23":           ("Erdos 23",
                      [r"erd[oe]s\s*#?\s*23\b"], [r"erdos\s*23\b"]),
    "e128":          ("Erdos 128",
                      [r"erd[oe]s\s*#?\s*128"], [r"erdos\s*128"]),
    "pebbling":      ("Pebbling number (Chung/Lemke)",
                      [r"pebbling"], [r"pebbling"]),
    "graceful":      ("Graceful labeling (Rosa)",
                      [r"graceful"], [r"graceful"]),
    "alspach":       ("Alspach (cycle decomposition)",
                      [r"alspach"], [r"alspach"]),
    "sidorenko":     ("Sidorenko",
                      [r"sidorenko", r"anti-?sidorenko"], [r"sidorenko"]),
    "meyniel":       ("Meyniel extremal",
                      [r"meyniel"], [r"meyniel"]),
    "bec":           ("Bollobas-Eldridge-Catlin",
                      [r"eldridge", r"catlin", r"bollob[aá]s"], [r"eldridge", r"catlin"]),
    "recon":         ("Reconstruction (Ulam)",
                      [r"reconstruction"], [r"reconstruction"]),
    "mo210811":      ("MathOverflow 210811",
                      [r"210811"], [r"210811"]),
    "kappa":         ("WOWII #291/#309/#372 (total domination)",
                      [r"total\s+domination", r"conjecture\s*#?\s*(291|309|372)"],
                      [r"total\s+domination"]),
    "zf":            ("Zero forcing inequality (TxGraffiti 2)",
                      [r"zero\s+forcing"], [r"zero\s+forcing"]),
}


def load_prs():
    p = os.path.join(RES, "prs_open_all.json")
    if not os.path.exists(p):
        return []
    with open(p, encoding="utf-8") as fh:
        return json.load(fh)


def load_palomar():
    recs, sources = [], []
    for fn in ("palomar_recent.json", "palomar_results.json", "palomar_browse_2026.json"):
        p = os.path.join(RES, fn)
        if not os.path.exists(p):
            continue
        try:
            with open(p, encoding="utf-8") as fh:
                d = json.load(fh)
        except Exception as e:                                    # noqa: BLE001
            sources.append("%s:PARSE_FAIL %s" % (fn, type(e).__name__))
            continue
        if isinstance(d, dict):
            ent = d.get("entries") or d.get("results") or []
        else:
            ent = d
        if isinstance(ent, dict):
            ent = ent.get("entries") or ent.get("results") or []
        n = 0
        for it in ent:
            if isinstance(it, dict):
                recs.append(it)
                n += 1
        sources.append("%s:%d" % (fn, n))
    return recs, sources


def text_of(rec):
    return " ".join(str(rec.get(k, "")) for k in
                    ("id", "title", "abstract", "theorem", "status", "statement", "tags"))


def main():
    prs = load_prs()
    pal, psrc = load_palomar()
    print("PR: %d открытых;  Palomar-записей: %d (%s)" % (len(prs), len(pal), ", ".join(psrc)))
    out = {}
    for key, (name, prx, rrx) in TARGETS.items():
        pre = [re.compile(r, re.I) for r in prx]
        pare = [re.compile(r, re.I) for r in rrx]
        hits_pr = []
        for p in prs:
            blob = (p.get("title") or "") + "\n" + (p.get("body") or "")[:2500]
            for rx in pre:
                if rx.search(blob):
                    hits_pr.append({"n": p["number"], "title": (p["title"] or "")[:110],
                                    "updated": (p.get("updated_at") or "")[:10]})
                    break
        hits_pal = []
        for rec in pal:
            t = text_of(rec)
            for rx in pare:
                if rx.search(t):
                    hits_pal.append({"id": rec.get("id"), "title": str(rec.get("title"))[:110],
                                     "status": rec.get("status")})
                    break
        out[key] = {"name": name,
                    "pr_open": len(hits_pr), "pr_hits": hits_pr[:8],
                    "palomar": len(hits_pal), "palomar_hits": hits_pal[:8]}
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(out, fh, ensure_ascii=False, indent=1)
    print("%-12s %-38s %6s %8s  %s" % ("key", "name", "PR", "Palomar", "флаг"))
    for key, v in out.items():
        flag = "ЧИСТО" if (v["pr_open"] == 0 and v["palomar"] == 0) else "ЕСТЬ ЗАЯВКИ"
        print("%-12s %-38s %6d %8d  %s" % (key, v["name"][:38], v["pr_open"], v["palomar"], flag))
    return 0


if __name__ == "__main__":
    sys.exit(main())
