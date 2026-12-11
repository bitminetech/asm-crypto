import Proofs.BlsG1InSubgroup.X86Literals

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.BlsG1Double (coordinates pointValue readPoint onCurve decode)
open Crypto.BlsG1Mul.Standard.X86_64 (ScalarResult)
open EthLib.Cryptography.Bls (Fp G1 blsX)

set_option maxRecDepth 16000

theorem scalar_setup_saved {adx again : Bool} {base : Val} {s : Cpu}
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (scalarSetupOffset again))
    (target : canonical (base + BitVec.ofInt 64 (scalarTarget adx)) = true) (i : Fin 6) :
    (scalarEntry adx again s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have args := scalar_arguments again adx base s live pc
  obtain ⟨offset,delta⟩ := scalar_sites adx again
  unfold scalarEntry
  rw [call_effect adx (scalarSite again) base _ (by rw [offset]; exact args.pc) args.live (by rwa [delta])]
  change ((execute (scalarArgs again) s).regs.set .rsp _).get (savedReg i) = _
  have other : ∀ j : Fin 6, savedReg j ≠ .rsp := by decide +kernel
  rw [Regs.get_set_ne _ _ _ _ (other i).symm]
  cases again
  · change (step (stackArg .rdx) (step (tableArg 64832#64) (step (move .rdi .rbx) s))).regs.get (savedReg i) = _
    rw [move_effect _ _ _ live, table_step _ _ (by exact live), stack_step _ _ (by exact live)]
    fin_cases i <;> simp (config := {decide := true}) [savedReg, Regs.get_set_ne]
  · change (step (move .rdx .rsp) (step (tableArg 64804#64) (step (stackArg .rdi) s))).regs.get (savedReg i) = _
    rw [stack_step _ _ live, table_step _ _ (by exact live), move_effect _ _ _ (by exact live)]
    fin_cases i <;> simp (config := {decide := true}) [savedReg, Regs.get_set_ne]

structure ScalarRetirement (base : Val) (again : Bool) (s t : Cpu) (p : G1 Fp) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (scalarCallOffset again) + 5#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : pointValue (byteView t.mem) (if again then s.regs.get .rsp else s.regs.get .rsp + 144#64) =
    coordinates (Crypto.BlsG1Mul.reference blsX p)

theorem scalar_retirement {adx again : Bool} {base : Val} (c : Invocation adx base)
    {s t : Cpu} {p : G1 Fp} (stage : AtScalar c again s)
    (entry : ScalarEntry adx again base s (scalarEntry adx again s))
    (fixed : ScalarLiteralLoaded base (scalarEntry adx again s))
    (result : ScalarResult (scalarEntry adx again s) t (scalarValue (scalarEntry adx again s) p)) :
    ScalarRetirement base again s t p := by
  refine ⟨result.returned.pc.trans entry.link,result.returned.live,?_,?_,?_⟩
  · rw [result.returned.stack,entry.stack]
    bv_omega
  · intro i
    exact (result.returned.saved i).trans (scalar_setup_saved stage.live stage.pc c.scalar_pc i)
  · have computed := result.value
    rw [entry.output, scalarValue, scalar_literal_value entry fixed] at computed
    exact computed

#print axioms scalar_retirement
namespace StandardScalar

theorem retire_wrapper_pair {base : Val} {again : Bool}
    (a b : Invocation false base) {s t : Cpu} {preA preB : List Event}
    (prefixA : LinkedReplay (linkedFamily false base) a.clipped a.cpu preA s)
    (prefixB : LinkedReplay (linkedFamily false base) b.clipped b.cpu preB t)
    (atA : AtScalar a again s) (atB : AtScalar b again t)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp) (samePoint : s.regs.get .rbx = t.regs.get .rbx)
    (extent : (scalarLiteralRegion base).Valid)
    (imageA : ImageFacts base a.cpu) (imageB : ImageFacts base b.cpu)
    (fixedA : ScalarLiteralLoaded base a.cpu) (fixedB : ScalarLiteralLoaded base b.cpu)
    (p q : G1 Fp)
    (validA : Crypto.BlsG1Neg.Valid (readPoint (byteView (scalarEntry false again s).mem)
      ((scalarEntry false again s).regs.get .rdi)))
    (validB : Crypto.BlsG1Neg.Valid (readPoint (byteView (scalarEntry false again t).mem)
      ((scalarEntry false again t).regs.get .rdi)))
    (pa : decode (readPoint (byteView (scalarEntry false again s).mem)
      ((scalarEntry false again s).regs.get .rdi)) = p)
    (pb : decode (readPoint (byteView (scalarEntry false again t).mem)
      ((scalarEntry false again t).regs.get .rdi)) = q)
    (curveA : onCurve p) (curveB : onCurve q) :
    ∃ x y events, LinkedReplay (linkedFamily false base) a.clipped s events x ∧
      LinkedReplay (linkedFamily false base) b.clipped t events y ∧
      ScalarRetirement base again s x p ∧ ScalarRetirement base again t y q ∧
      ScalarResult (scalarEntry false again s) x (Crypto.BlsG1Mul.reference blsX p) ∧
      ScalarResult (scalarEntry false again t) y (Crypto.BlsG1Mul.reference blsX q) ∧
      events.length = 4 + scalarCount false := by
  obtain ⟨setupA,entryA⟩ := scalar_setup a atA (a.image_after prefixA .wrapper)
  obtain ⟨setupB,entryB⟩ := scalar_setup b atB (b.image_after prefixB .wrapper)
  let toA := prefixA.append setupA
  let toB := prefixB.append setupB
  let callA := of_parent a entryA atA.stack atA.point extent
    (fun r => a.image_after toA (.scalarStandard r)) (imageA.preserved a toA) validA (pa.symm ▸ curveA)
  let callB := of_parent b entryB atB.stack atB.point extent
    (fun r => b.image_after toB (.scalarStandard r)) (imageB.preserved b toB) validB (pb.symm ▸ curveB)
  have valueA : pointValue (byteView (scalarEntry false again s).mem) ((scalarEntry false again s).regs.get .rdi) = coordinates p := by
    rw [← pa, Crypto.BlsG1Double.decode_coordinates _ validA, Crypto.BlsG1Double.point_value]
  have valueB : pointValue (byteView (scalarEntry false again t).mem) ((scalarEntry false again t).regs.get .rdi) = coordinates q := by
    rw [← pb, Crypto.BlsG1Double.decode_coordinates _ validB, Crypto.BlsG1Double.point_value]
  have fixed (c : Invocation false base) {out : Cpu} {events : List Event}
      (path : LinkedReplay (linkedFamily false base) c.clipped c.cpu events out)
      (loaded : ScalarLiteralLoaded base c.cpu) : ScalarLiteralLoaded base out := by
    apply ScalarLiteralLoaded.preserved path _ loaded
    intro j fits grant
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ extent j fits
    exact c.immutable _ (.inr (.inl inside)) grant.2
  have exA := fixed a toA fixedA
  have exB := fixed b toB fixedB
  obtain ⟨x,y,childEvents,childA,childB,resA,resB,count⟩ :=
    retire_child_pair callA callB rfl rfl rfl rfl
      (scalar_input_public entryA entryB sameStack samePoint) p q valueA valueB
  have trace := scalar_setup_public atA atB sameStack
  have aResult := scalar_retirement a atA entryA exA resA
  have bResult := scalar_retirement b atB entryB exB resB
  change ScalarResult (scalarEntry false again s) x (scalarValue (scalarEntry false again s) p) at resA
  change ScalarResult (scalarEntry false again t) y (scalarValue (scalarEntry false again t) q) at resB
  rw [scalarValue, scalar_literal_value entryA exA] at resA
  rw [scalarValue, scalar_literal_value entryB exB] at resB
  exact ⟨x,y,_,setupA.append childA,trace.symm ▸ setupB.append childB,aResult,bResult,resA,resB,by simp [count]⟩

#print axioms retire_wrapper_pair

end StandardScalar

namespace ADXScalar

theorem retire_wrapper_pair {base : Val} {again : Bool}
    (a b : Invocation true base) {s t : Cpu} {preA preB : List Event}
    (prefixA : LinkedReplay (linkedFamily true base) a.clipped a.cpu preA s)
    (prefixB : LinkedReplay (linkedFamily true base) b.clipped b.cpu preB t)
    (atA : AtScalar a again s) (atB : AtScalar b again t)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp) (samePoint : s.regs.get .rbx = t.regs.get .rbx)
    (extent : (scalarLiteralRegion base).Valid)
    (imageA : ImageFacts base a.cpu) (imageB : ImageFacts base b.cpu)
    (fixedA : ScalarLiteralLoaded base a.cpu) (fixedB : ScalarLiteralLoaded base b.cpu)
    (p q : G1 Fp)
    (validA : Crypto.BlsG1Neg.Valid (readPoint (byteView (scalarEntry true again s).mem)
      ((scalarEntry true again s).regs.get .rdi)))
    (validB : Crypto.BlsG1Neg.Valid (readPoint (byteView (scalarEntry true again t).mem)
      ((scalarEntry true again t).regs.get .rdi)))
    (pa : decode (readPoint (byteView (scalarEntry true again s).mem)
      ((scalarEntry true again s).regs.get .rdi)) = p)
    (pb : decode (readPoint (byteView (scalarEntry true again t).mem)
      ((scalarEntry true again t).regs.get .rdi)) = q)
    (curveA : onCurve p) (curveB : onCurve q) :
    ∃ x y events, LinkedReplay (linkedFamily true base) a.clipped s events x ∧
      LinkedReplay (linkedFamily true base) b.clipped t events y ∧
      ScalarRetirement base again s x p ∧ ScalarRetirement base again t y q ∧
      ScalarResult (scalarEntry true again s) x (Crypto.BlsG1Mul.reference blsX p) ∧
      ScalarResult (scalarEntry true again t) y (Crypto.BlsG1Mul.reference blsX q) ∧
      events.length = 4 + scalarCount true := by
  obtain ⟨setupA,entryA⟩ := scalar_setup a atA (a.image_after prefixA .wrapper)
  obtain ⟨setupB,entryB⟩ := scalar_setup b atB (b.image_after prefixB .wrapper)
  let toA := prefixA.append setupA
  let toB := prefixB.append setupB
  let callA := of_parent a entryA atA.stack atA.point extent
    (fun r => a.image_after toA (.scalarADX r)) (imageA.preserved a toA) validA (pa.symm ▸ curveA)
  let callB := of_parent b entryB atB.stack atB.point extent
    (fun r => b.image_after toB (.scalarADX r)) (imageB.preserved b toB) validB (pb.symm ▸ curveB)
  have valueA : pointValue (byteView (scalarEntry true again s).mem) ((scalarEntry true again s).regs.get .rdi) = coordinates p := by
    rw [← pa, Crypto.BlsG1Double.decode_coordinates _ validA, Crypto.BlsG1Double.point_value]
  have valueB : pointValue (byteView (scalarEntry true again t).mem) ((scalarEntry true again t).regs.get .rdi) = coordinates q := by
    rw [← pb, Crypto.BlsG1Double.decode_coordinates _ validB, Crypto.BlsG1Double.point_value]
  have fixed (c : Invocation true base) {out : Cpu} {events : List Event}
      (path : LinkedReplay (linkedFamily true base) c.clipped c.cpu events out)
      (loaded : ScalarLiteralLoaded base c.cpu) : ScalarLiteralLoaded base out := by
    apply ScalarLiteralLoaded.preserved path _ loaded
    intro j fits grant
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ extent j fits
    exact c.immutable _ (.inr (.inl inside)) grant.2
  have exA := fixed a toA fixedA
  have exB := fixed b toB fixedB
  obtain ⟨x,y,childEvents,childA,childB,resA,resB,count⟩ :=
    retire_child_pair callA callB rfl rfl rfl rfl
      (scalar_input_public entryA entryB sameStack samePoint) p q valueA valueB
  have trace := scalar_setup_public atA atB sameStack
  have aResult := scalar_retirement a atA entryA exA resA
  have bResult := scalar_retirement b atB entryB exB resB
  change ScalarResult (scalarEntry true again s) x (scalarValue (scalarEntry true again s) p) at resA
  change ScalarResult (scalarEntry true again t) y (scalarValue (scalarEntry true again t) q) at resB
  rw [scalarValue, scalar_literal_value entryA exA] at resA
  rw [scalarValue, scalar_literal_value entryB exB] at resB
  exact ⟨x,y,_,setupA.append childA,trace.symm ▸ setupB.append childB,aResult,bResult,resA,resB,by simp [count]⟩

#print axioms retire_wrapper_pair

end ADXScalar

end Crypto.BlsG1InSubgroup.X86_64
