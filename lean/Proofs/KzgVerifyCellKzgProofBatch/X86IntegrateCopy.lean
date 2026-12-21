import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateAddSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.ChaCha20.X86_64 (execute)
open Sum.VectorCopy (moves copied)
def restored (s : Cpu) := Sum.restore s
def placed (s : Cpu) := copied (restored s)

theorem restore_effect (s : Cpu) (live : s.ms = none) :
    let t := restored s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 5#64 ∧
    t.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp + 120#64) :=
  Sum.restore_effect s live

theorem restore_trace (s t : Cpu) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .restore) s = Native.eventsFor (code .restore) t :=
  Sum.restore_trace s t pc sp

theorem copy_path (pos : s.rip = c.base + 1478#64) (image : Installed c s) (live : s.ms = none)
    (rights : Grants c .restore s) (vector : Sum.VectorCopy.Ready c (restored s) moves) :
    Path c s (Native.eventsFor (code .restore) s) (restored s) ∧
    Sum.VectorCopy.Walk c (restored s) (Sum.VectorCopy.trace moves (restored s)) (placed s) ∧ Installed c (placed s) := by
  refine ⟨replay .restore s pos image rights,?_⟩
  obtain ⟨k,mem,pc,_⟩ := restore_effect s live
  rw [pos,BitVec.add_assoc] at pc
  have step := Sum.VectorCopy.replay (off := 1483) (vectors c.adx) pc (Blocks.sameImage image mem) vector
  rw [placed,← Sum.VectorCopy.effect _ (k.2.2.2.2.2.2.2.trans live)]
  exact step

#print axioms restore_effect
#print axioms restore_trace
#print axioms copy_path
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
