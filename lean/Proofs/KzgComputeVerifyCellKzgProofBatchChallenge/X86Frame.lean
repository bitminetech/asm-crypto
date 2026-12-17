import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Screen
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_outside saveSlots saveRegister)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

def spill (s : Cpu) : Region := ⟨s.regs.get .rsp - 48#64,48⟩
def linkSlot (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def saved (s : Cpu) := framed s

variable {s u : Cpu} {b : Buffers} {q : Request}

theorem saved_away (valid : (spill s).Valid) {r : Region} (apart : (spill s).Disjoint r) :
    Same (byteView s.mem) (byteView (saved s).mem) r := by
  intro p hit
  have outside := caller_outside_delta _ valid p (fun h => apart p ⟨h,hit⟩)
  exact same_cell_of_read (frame_saved_outside .entry s p outside)

theorem saved_inputs (v : b.Valid q) (valid : (spill s).Valid)
    (apart : ∀ r ∈ b.shared, (spill s).Disjoint r)
    (scratch : (spill s).Disjoint b.scratch)
    (a : b.Headers q (byteView s.mem)) (p : b.Payload q (byteView s.mem)) :
    b.Headers q (byteView (saved s).mem) ∧ b.Payload q (byteView (saved s).mem) := by
  have keep : b.InputsKept (byteView s.mem) (byteView (saved s).mem) :=
    fun r hr => saved_away valid (apart r hr)
  exact ⟨a.transport v keep (saved_away valid scratch),p.transport v keep⟩

theorem restore_saved (valid : (spill s).Valid)
    (same : Same (byteView (saved s).mem) (byteView u.mem) (spill s))
    (live : u.ms = none) (stack : u.regs.get .rsp = s.regs.get .rsp - 72#64)
    (linkValid : (linkSlot s).Valid)
    (link : Same (byteView s.mem) (byteView u.mem) (linkSlot s))
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    FinishReady s u := by
  refine ⟨live,stack,?_,target,?_⟩
  · rw [byteView_read64,byteView_read64 s.mem]
    exact link.first linkValid (Nat.le_refl _)
  · intro i
    refine Eq.trans ?_ (frame_saved_word .entry s i)
    rw [byteView_read64,byteView_read64]
    exact same.word valid (savedOffset i) (by change _ ≤ 48;unfold savedOffset;omega)

#print axioms saved_inputs
#print axioms restore_saved
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
