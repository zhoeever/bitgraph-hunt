; case02: adversarial CFG - 6 blocks, 10 edges
; arms are scored in captured fall-through weight (the T04 metric); blocks are written here in the rpo order; branch_weights are the integers q of the q/64 profile (f x 64), so llc optimises exactly the profile that was scored
declare void @consume(i32)
@ctr = internal global i32 0, align 4
define i32 @case02(i32 %a) !prof !0 {
entry:
  %v0 = load volatile i32, ptr @ctr, align 4
  %u0 = add i32 %v0, 0
  call void @consume(i32 %u0)
  %c0 = icmp eq i32 %v0, -1
  br i1 %c0, label %b1, label %b5, !prof !1
b1:
  %v1 = load volatile i32, ptr @ctr, align 4
  %u1 = add i32 %v1, 1
  call void @consume(i32 %u1)
  %c1 = icmp eq i32 %v1, -1
  br i1 %c1, label %b2, label %b3, !prof !2
b2:
  %v2 = load volatile i32, ptr @ctr, align 4
  %u2 = add i32 %v2, 2
  call void @consume(i32 %u2)
  %c2 = icmp eq i32 %v2, -1
  br i1 %c2, label %b1, label %b4, !prof !3
b4:
  %v4 = load volatile i32, ptr @ctr, align 4
  %u4 = add i32 %v4, 4
  call void @consume(i32 %u4)
  %c4 = icmp eq i32 %v4, -1
  br i1 %c4, label %b1, label %b5, !prof !4
b5:
  %v5 = load volatile i32, ptr @ctr, align 4
  %u5 = add i32 %v5, 5
  call void @consume(i32 %u5)
  %c5 = icmp eq i32 %v5, -1
  br i1 %c5, label %b3, label %b4, !prof !5
b3:
  %v3 = load volatile i32, ptr @ctr, align 4
  %u3 = add i32 %v3, 3
  call void @consume(i32 %u3)
  ret i32 %u3
}
!0 = !{!"function_entry_count", i64 100000}
!1 = !{!"branch_weights", i32 3, i32 64}
!2 = !{!"branch_weights", i32 3, i32 64}
!3 = !{!"branch_weights", i32 3, i32 1}
!4 = !{!"branch_weights", i32 61, i32 1}
!5 = !{!"branch_weights", i32 3, i32 62}
