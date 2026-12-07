import Proofs.SHA512Final.X86PublicTail

namespace Crypto.SHA512Final.X86_64

open X86

set_option maxRecDepth 16384 in
theorem optional_extra_matched {base s t x y a b}
    (left : ReturnEntry base a s x) (right : ReturnEntry base b t y)
    (rightsS : BlocksAuthority base a s) (rightsT : BlocksAuthority base b t)
    (pub : PublicEntry s t x y) :
    ∃ events, LinkedReplay base a (selected s x) events (lengthReady s x) ∧
      LinkedReplay base b (selected t y) events (lengthReady t y) ∧ events.length ≤ 10157 := by
  have equal := congrArg (fun count : Val => count.toNat % 128) pub.count
  by_cases short : x.count.toNat % 128 < 112
  · have shortT : y.count.toNat % 128 < 112 := (congrArg (· < 112) equal).mp short
    have hs : lengthReady s x = selected s x := if_pos short
    have ht : lengthReady t y = selected t y := if_pos shortT
    exact ⟨[], hs.symm ▸ LinkedReplay.nil _, ht.symm ▸ LinkedReplay.nil _, by decide⟩
  · have shortT : ¬y.count.toNat % 128 < 112 := fun h => short ((congrArg (· < 112) equal).mpr h)
    have hs : lengthReady s x = clearAfterExtra s x := if_neg short
    have ht : lengthReady t y = clearAfterExtra t y := if_neg shortT
    obtain ⟨es, l, r, bound⟩ := extra_matched left right rightsS rightsT pub
      (Nat.le_of_not_gt short) (Nat.le_of_not_gt shortT)
    exact ⟨es, hs.symm ▸ l, ht.symm ▸ r, bound⟩

set_option maxRecDepth 16384 in
theorem paired {base s t x y a b}
    (left : ReturnEntry base a s x) (right : ReturnEntry base b t y)
    (rightsS : BlocksAuthority base a s) (rightsT : BlocksAuthority base b t)
    (pub : PublicEntry s t x y) :
    ∃ events, LinkedReplay base a s events (done s x) ∧
      LinkedReplay base b t events (done t y) ∧ events.length ≤ 22500 := by
  obtain ⟨_, openS, openT, aCount⟩ := opening_matched left.toEntry right.toEntry pub
  obtain ⟨_, padS, padT, bCount⟩ := padding_matched left.toEntry right.toEntry pub
  obtain ⟨_, branchS, branchT, cCount⟩ := selection_matched left.toEntry right.toEntry pub
  obtain ⟨_, extraS, extraT, dCount⟩ := optional_extra_matched left right rightsS rightsT pub
  obtain ⟨_, lastS, lastT, eCount⟩ := last_matched left right rightsS rightsT pub
  obtain ⟨_, retS, retT, fCount⟩ := return_matched left right pub
  exact ⟨_, ((((openS.append padS).append branchS).append extraS).append lastS).append retS,
    ((((openT.append padT).append branchT).append extraT).append lastT).append retT,
    by simp only [List.length_append]; omega⟩

end Crypto.SHA512Final.X86_64
