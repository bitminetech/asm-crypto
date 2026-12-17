import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Screen
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

variable {s u : Cpu} {b : Buffers} {q : Request}

def installed (s : Cpu) := execute request s

theorem LengthInputs.place (a : LengthInputs s b q) (v : b.Ready q)
    (frame : LocalFrame s b) :
    let u := installed s
    Placed s u b q ∧ b.Payload q (byteView u.mem) ∧ b.Built q (byteView u.mem) 0 ∧
    u.mem.readSize .q (u.regs.get .rsp + 16#64) = 0 := by
  have raw : Raw s b q :=
    ⟨a.headers.lists,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,a.dest,
      a.live,a.m,(saved_n v frame a.dest).trans a.n⟩
  have placed := request_effect s b q raw
  exact ⟨placed,placed.start v frame a.payload⟩

theorem Placed.localFrame (p : Placed s u b q) (f : LocalFrame s b) :
    LocalFrame u b := by
  have eq : locals u = locals s := by unfold locals;rw [p.stack]
  exact ⟨by rw [eq];exact f.valid,by rw [eq];exact f.apart,fun r hr => by rw [eq];exact f.inputs r hr⟩

theorem Placed.locals_kept (p : Placed s u b q) (v : b.Ready q) (f : LocalFrame s b) :
    ∀ i : Fin 2, u.mem.readSize .q (u.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) := by
  intro i
  rw [p.stack,byteView_read64,byteView_read64 s.mem,p.memory]
  have a := regionSlice_valid (locals s) (8 * i.val) 8 f.valid (by change _ ≤ 24;omega)
  have slot := regionSlice_inside (locals s) (8 * i.val) 8 f.valid (by change _ ≤ 24;omega)
  have sep := regionSlices_disjoint (locals s) (8 * i.val) 8 16 8 f.valid
    (by omega) (by change _ ≤ 24;decide)
  have keep := write_away (b.install q (byteView s.mem)) _ 0
    (regionSlice_valid (locals s) 16 8 f.valid (by change _ ≤ 24;decide))
    (r := regionSlice (locals s) (8 * i.val) 8) (fun x hit => sep x ⟨hit.2,hit.1⟩)
  have req := v.inside b.request (by simp)
  have still : Same (byteView s.mem) (b.install q (byteView s.mem))
      (regionSlice (locals s) (8 * i.val) 8) := by
    exact v.install_kept _ fun x hit => f.apart x ⟨req.2 x hit.1,slot x hit.2⟩
  exact (still.trans keep).first a (Nat.le_refl _)

#print axioms LengthInputs.place
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
