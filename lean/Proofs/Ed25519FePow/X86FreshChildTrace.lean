import Proofs.Ed25519FePow.X86FreshFragments
import Proofs.Ed25519FeMul.X86Public

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (loaded localAccesses)
open Crypto.X25519.Mul.X86_64 (SamePublic publicEvents publicEvents_append pure_observe)
open Crypto.Ed25519.FeMul.X86_64 (serial_public_ed)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess)

theorem child_events_eq {base : Val} {c d : Call base} {square : Bool} {s t : Cpu}
    (x : ChildSite c square s) (y : ChildSite d square t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents (childEventCode square) s = publicEvents (childEventCode square) t := by
  have xArg := mulSite_arguments square s x.live
  have yArg := mulSite_arguments square t y.live
  have args : publicEvents (mulArgs square) s = publicEvents (mulArgs square) t := by
    apply pure_observe ?_ ?_ (x.pc.trans y.pc.symm) xArg.live yArg.live
    · intro i present u
      cases square
      all_goals
        simp only [mulArgs, Bool.false_eq_true, if_false, if_true, powerSquareArgs, powerProductArgs,
          List.mem_cons, List.not_mem_nil, or_false] at present
        rcases present with rfl | rfl | rfl <;> rfl
    · cases square <;> decide +kernel
  let l := mulSite square s
  let r := mulSite square t
  have lCall := x.callPlacement
  have rCall := y.callPlacement
  have lStack : l.regs.get .rsp = r.regs.get .rsp := xArg.stack.trans (stack.trans yArg.stack.symm)
  have calls : publicEvents [seedCall (mulDisp square)] l = publicEvents [seedCall (mulDisp square)] r := by
    change [(l.rip, seedCall (mulDisp square), seedCallAccess l)] = [(r.rip, seedCall (mulDisp square), seedCallAccess r)]
    rw [show l.rip = r.rip from lCall.site.trans rCall.site.symm]
    simp only [seedCallAccess, lStack]
  have lFacts := x.childFacts
  have rFacts := y.childFacts
  have lPC := (mulEntry_replays square base c.auth s lCall).pc
  have rPC := (mulEntry_replays square base d.auth t rCall).pc
  have atChild : SamePublic (mulEntry square s) (mulEntry square t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [lPC, rPC, lCall.site, rCall.site]
    · rw [lFacts.stack, rFacts.stack, stack]
    · rw [lFacts.right, rFacts.right, stack]
    · rw [lFacts.output, rFacts.output, stack]
    · rw [lFacts.left, rFacts.left, stack]
  have lGrant := x.grants
  have rGrant := y.grants
  have leaf := serial_public_ed atChild lFacts.live rFacts.live lGrant.left lGrant.right rGrant.left rGrant.right
  unfold childEventCode
  simp only [List.append_assoc, publicEvents_append]
  exact congrArg₂ List.append args (congrArg₂ List.append calls leaf)

end Crypto.Ed25519.FePow.X86_64
