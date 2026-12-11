-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Arith.Lattices.B6CollinearClassification

open D5.S3.Arith.Lattices.B6CollinearClassification

private def toUpstream (T : B6LatticeTriangle) : Triangle :=
  ⟨T.a, T.b, T.c, T.nondegenerate⟩

private def fromUpstream (T : Triangle) : B6LatticeTriangle :=
  ⟨T.a, T.b, T.c, T.nondegenerate⟩

private theorem b6Collinear_equiv (k : ℕ) : IsB6Collinear k ↔ B6Collinear k := by
  constructor
  · rintro ⟨T, hB, hI, hall⟩
    refine ⟨toUpstream T, hB, hI, ?_⟩
    intro U hBU hIU
    exact hall (fromUpstream U) hBU hIU
  · rintro ⟨T, hB, hI, hall⟩
    refine ⟨fromUpstream T, hB, hI, ?_⟩
    intro U hBU hIU
    exact hall (toUpstream U) hBU hIU

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  exact (b6Collinear_equiv k).trans (b6_collinear_iff_unconditional k hk)
