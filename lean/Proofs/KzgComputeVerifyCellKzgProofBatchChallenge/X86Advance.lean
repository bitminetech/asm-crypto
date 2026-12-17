import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Checks
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Loop
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.X86_64 (byteView_write64)

variable {s u : Cpu} {b : Buffers} {q : Request} {p : Phase} {i k : Nat}

theorem Working.set_counter (a : Working s b q k) (value : Val)
    (regs : u.regs = s.regs) (live : u.ms = none)
    (mem : u.mem = s.mem.writeSize .q (counter s) value) :
    Working u b q k ∧ u.mem.readSize .q (counter u) = value := by
  have seen (r : Region) (away : (locals s).Disjoint r) :
      Same (byteView s.mem) (byteView u.mem) r := by
    rw [mem,byteView_write64]
    exact store_local _ _ a.frame.valid 16 (by decide) r away
  have saved (r : Region) (inside : ∀ x, r.Contains x → b.scratch.Contains x) :
      Same (byteView s.mem) (byteView u.mem) r :=
    seen _ fun x hit => a.frame.apart x ⟨inside x hit.2,hit.1⟩
  have slot (j : Nat) (fit : j + 8 ≤ 16) :
      u.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 j) =
        s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 j) := by
    rw [mem,byteView_read64,byteView_read64 s.mem,byteView_write64]
    have sep := regionSlices_disjoint _ j 8 16 8 a.frame.valid fit (by change _ ≤ 24;decide)
    have stable := write_away (byteView s.mem) _ value
      (regionSlice_valid _ 16 8 a.frame.valid (by change _ ≤ 24;decide))
      (r := regionSlice (locals s) j 8) (fun x hit => sep x ⟨hit.2,hit.1⟩)
    exact stable.first (regionSlice_valid _ j 8 a.frame.valid (by change _ ≤ 24;omega)) (Nat.le_refl _)
  have frame : LocalFrame u b := by
    have eq : locals u = locals s := by unfold locals;rw [regs]
    constructor <;> rw [eq]
    · exact a.frame.valid
    · exact a.frame.apart
    · exact a.frame.inputs
  refine ⟨⟨a.ready,a.payload.transport a.ready.toValid (fun r hr => seen r (a.frame.inputs r hr)),
    a.table.move a.ready (saved _ (a.ready.inside _ (by simp)).2)
      (saved _ (a.ready.inside _ (by simp)).2),?_,?_,?_,?_,?_,?_,?_,?_,live,frame⟩,?_⟩
  · rw [regs,a.commitments]
  · rw [regs,a.commitmentIndices]
  · rw [regs,a.cellIndices]
  · rw [regs,a.cells]
  · rw [regs,a.proofs]
  · rw [regs,a.dest]
  · have zero := slot 0 (by decide)
    simp only [BitVec.add_zero] at zero
    rw [regs,zero,a.m]
  · rw [regs,slot 8 (by decide),a.n]
  · have eq : counter u = counter s := by unfold counter;rw [regs]
    rw [eq,mem,byteView_read64,byteView_write64,stored]

theorem Working.bump (a : Working s b q k) (back : Val) :
    Working (increment s back) b q k ∧
    (increment s back).mem.readSize .q (counter (increment s back)) =
      s.mem.readSize .q (counter s) + 1#64 ∧ (increment s back).rip = s.rip + back := by
  have registers : (increment s back).regs = s.regs := rfl
  have running : (increment s back).ms = none := a.live
  have written : (increment s back).mem =
      s.mem.writeSize .q (counter s) (s.mem.readSize .q (counter s) + 1#64) := rfl
  obtain ⟨d,cur⟩ := a.set_counter _ registers running written
  exact ⟨d,cur,rfl⟩

theorem Working.set_index (a : Working s b q k) (value : Val)
    (regs : u.regs = s.regs.set .rax value) (live : u.ms = none) (mem : u.mem = s.mem) :
    Working u b q k ∧ u.regs.get .rax = value := by
  have sp : u.regs.get .rsp = s.regs.get .rsp := by rw [regs];rfl
  obtain ⟨f,m,n,_⟩ := a.keep_locals sp (by rw [mem];exact fun _ _ => rfl)
  refine ⟨⟨a.ready,by rw [mem];exact a.payload,by rw [mem];exact a.table,
    ?_,?_,?_,?_,?_,?_,m,n,live,f⟩,?_⟩
  · rw [regs];exact a.commitments
  · rw [regs];exact a.commitmentIndices
  · rw [regs];exact a.cellIndices
  · rw [regs];exact a.cells
  · rw [regs];exact a.proofs
  · rw [regs];exact a.dest
  · rw [regs];rfl

def backBytes : Phase → BitVec 64
  | .commit => -44#64
  | .index => -22#64
  | .proof => -37#64
  | .cell => -46#64

def advanceLoop (s : Cpu) : Phase → Cpu
  | .commit => execute (commitNext ++ commitBack) s
  | .index => execute (indexNext ++ indexBack) s
  | .proof => execute (proofNext ++ proofBack) s
  | .cell => execute (cellNext ++ cellBack) s

theorem Working.advance (a : Working s b q (p.filled q (i+1)))
    (pos : cursor s p = BitVec.ofNat 64 i) (bound : i < p.count q)
    (target : canonical (s.rip + backBytes p) = true) :
    AtHead (advanceLoop s p) b q p (i+1) ∧
    (advanceLoop s p).rip = s.rip + backBytes p := by
  have step : cursor s p + 1#64 = BitVec.ofNat 64 (i+1) := by
    rw [pos,BitVec.ofNat_add]
  cases p
  · rw [advanceLoop,commit_advance s a.live target]
    obtain ⟨d,cur,pc⟩ := a.bump (-44#64)
    change s.mem.readSize .q (counter s) + 1#64 = _ at step
    exact ⟨⟨d,cur.trans step,bound⟩,pc⟩
  · rw [advanceLoop,index_advance s a.live target]
    obtain ⟨d,cur⟩ := a.set_index (u := nextIndex s (-22#64))
      (s.regs.get .rax + 1#64) rfl a.live rfl
    change s.regs.get .rax + 1#64 = _ at step
    exact ⟨⟨d,cur.trans step,bound⟩,rfl⟩
  · rw [advanceLoop,proof_advance s a.live target]
    obtain ⟨d,cur,pc⟩ := a.bump (-37#64)
    change s.mem.readSize .q (counter s) + 1#64 = _ at step
    exact ⟨⟨d,cur.trans step,bound⟩,pc⟩
  · rw [advanceLoop,cell_advance s a.live target]
    obtain ⟨d,cur,pc⟩ := a.bump (-46#64)
    change s.mem.readSize .q (counter s) + 1#64 = _ at step
    exact ⟨⟨d,cur.trans step,bound⟩,pc⟩

#print axioms Working.advance
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
