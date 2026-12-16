import Proofs.KzgQuotientInDomain.X86Capture
import Proofs.KzgBatchInverse.X86Exit

namespace Crypto.Kzg.QuotientInDomain.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s origin : Cpu}

/-- The exit block is byte-for-byte the same status and frame restoration
    sequence used by batch inversion. The larger nested call area is dead here. -/
theorem finish_same : finish = Crypto.Kzg.BatchInverse.X86_64.restore := by decide +kernel

abbrev zeroed := Crypto.Kzg.BatchInverse.X86_64.zeroed
def exitState (s : Cpu) := execute finish s
abbrev savedMemory := Crypto.Kzg.BatchInverse.X86_64.savedMemory

def Saved (origin s : Cpu) := ∀ p, (layoutAt origin).savedArea.Contains p →
  (byteView s.mem).cells p = (savedMemory origin).cells p

theorem save_valid (good : (layoutAt origin).Good) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 472 + 48 ≤ 520;decide)

theorem subframe (good : (layoutAt origin).Good) : (Crypto.Kzg.BatchInverse.X86_64.layoutAt origin).Good := by
  have space := good.room
  change 520 ≤ (origin.regs.get .rsp).toNat at space
  exact Crypto.Kzg.BatchInverse.X86_64.stack_good origin (by omega)

theorem Saved.for_exit (h : Saved origin s) (good : (layoutAt origin).Good) :
    Crypto.Kzg.BatchInverse.X86_64.Saved origin s := by
  intro p hp
  apply h
  rw [good.saved_eq]
  rw [(subframe good).saved_eq] at hp
  exact hp

theorem exit_eq (s : Cpu) : exitState s = Crypto.Kzg.BatchInverse.X86_64.exitState s := by
  rw [exitState,finish_same]
  rfl

theorem exit_effect (h : Saved origin s) (good : (layoutAt origin).Good)
    (sp : s.regs.get .rsp = (layoutAt origin).low) (live : s.ms = none)
    (target : canonical (origin.mem.readSize .q (origin.regs.get .rsp)) = true)
    (link : s.mem.readSize .q (origin.regs.get .rsp) = origin.mem.readSize .q (origin.regs.get .rsp)) :
    Crypto.Kzg.BatchInverse.X86_64.Returned origin (zeroed s) (exitState s) := by
  rw [exit_eq]
  exact Crypto.Kzg.BatchInverse.X86_64.exit_effect (h.for_exit good) (subframe good) sp live target link

end Crypto.Kzg.QuotientInDomain.X86_64
