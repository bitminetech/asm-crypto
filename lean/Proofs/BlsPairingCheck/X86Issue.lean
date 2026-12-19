import Proofs.BlsPairingCheck.X86Publish

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

def issued (s : X86.Cpu) : Trace := observations publish s

theorem Cursor.issue (h : Cursor start auth l 1547 i n k s) :
    let t := execute publish s
    Path start auth s (issued s) t ∧ Active start auth l t ∧ Preserved s t ∧
    t.rip = start.rip + 1557#64 ∧
    memory t = (memory s).write64 l.valid (if zeroFlag s then 1 else 0) := by
  have a := h.active
  have ptr := h.ptrs.output
  have v := a.access.frame
  have write := fun p hit => a.access.writes p (.inl hit)

  have eff := publish_effect (l := l) ptr a.live
  have first := register_at (i := flagOp) (offset := 1547) (data := []) a.placed a.live h.pc
    (by decide) publish_checked.2.1 publish_checked.1 .equal rfl (by simp)
  let u := X86.step flagOp s
  have next : Placed start u auth :=
    ⟨fun i => first.keeps_code (a.placed.execute i) (a.placed.image i), a.placed.execute⟩
  have fact : u.rip = start.rip + BitVec.ofNat 64 1550 ∧ u.ms = none ∧ u.regs.get .r12 = l.valid := by
    unfold u flagOp
    rw [step_setcc_reg .e .rax a.live]
    exact ⟨by simp [h.pc,BitVec.add_assoc],a.live,ptr⟩
  have grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth publish.tail u := by
    refine ⟨⟨[],rfl,by simp⟩,⟨[⟨true,l.valid,8⟩],?_,?_⟩,trivial⟩
    · rw [step_movx .zero .d .b .rax .rax fact.2.1]
      simp (config := {decide := true}) [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        saveWord,fromReg,Ea.addr,Ea.offset,fact.2.2,Regs.get_set_ne]
    · intro acc hit p incl
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j,fit,rfl⟩ := incl
      exact write _ (caller_region_contains_offset _ v.output j fit)
  have tail := scalar_observations publish_checked.2.2 fact.1 grants (eff.1.live.trans a.live) next
  have run : Path start auth s (issued s) (execute publish s) := .append (.register first) (.wrapper tail)
  refine ⟨run,⟨a.access,LinkedReplay.placed tail next,a.fits,eff.1.stack.trans a.top,a.stackAligned,
    a.code,eff.1.live.trans a.live,a.targets,a.links⟩,eff.1,?_,eff.2.2⟩
  rw [eff.2.1,h.pc,BitVec.add_assoc]
  rfl

#print axioms Cursor.issue

end Crypto.BlsPairingCheck.X86_64
