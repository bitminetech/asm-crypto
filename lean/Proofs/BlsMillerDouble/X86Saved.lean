import Proofs.BlsMillerDouble.X86Geometry
import Proofs.BlsMiller.Saved
import Proofs.ARM64.ImportedCallerEntry
import Proofs.BlsFp12CyclotomicPow.X86Read

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsMillerDouble.X86_64

open Crypto.BlsMiller (Partition Extents saves)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory pushedMemory)
open Crypto.X86_64 (savedReg byteView)

theorem partition (s : X86.Cpu) : Partition (locations s) 824 48 :=
  ⟨geometry s, by decide, by change 768 + 48 ≤ 824; decide⟩

theorem saves_exact (s : X86.Cpu) :
    saves (locations s) 824 48 = ⟨s.regs.get .rsp - 48#64, 48⟩ := by
  have addr : s.regs.get .rsp - 1144#64 + 1096#64 = s.regs.get .rsp - 48#64 := by bv_omega
  exact congrArg (fun p => Crypto.Baseline.Region.mk p 48) addr

theorem saved_words {s t u : X86.Cpu} (e : Extents (locations s) 824)
    (cap : Captured s t)
    (same : ∀ p, (saves (locations s) 824 48).Contains p →
      (byteView u.mem).cells p = (byteView t.mem).cells p) (i : Fin 6) :
    u.mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = s.regs.get (savedReg i) := by
  have valid := (partition s).valid e
  rw [saves_exact] at valid same
  trans t.mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)))
  · rw [Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by
      change 8 * (5 - i.val) + j.val < 48
      omega)
  rw [cap.memory, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

#print axioms partition
#print axioms saves_exact
#print axioms saved_words

end Crypto.BlsMillerDouble.X86_64
