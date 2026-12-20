import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCopySetup

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open Crypto.AES128CTR.RISCV64.Op (core)
open PointArgs (Path)

structure Entry (r : PointRow) (p : Placement) (base : Addr) (s : CPU) : Prop where
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset r.proof)
  code : Placed.Installed p base s
  exec : CodeGrants (Calls.bytes p) base s
  access : DataGrants ((ops r.proof).map core) s
  idx : index r.proof s = BitVec.ofNat 64 r.index
  src : s.reg (source r.proof) = r.input.base
  cursor : s.reg 24 = (Transcript.record r.scratch r.count r.index).base + if r.proof then 48#64 else 0#64
  read : ∀ i < 6, s.mem.canRead (r.source.base + BitVec.ofNat 64 (8 * i)) 8 = true
  write : ∀ i < 6, s.mem.canWrite ((Transcript.dest r).base + BitVec.ofNat 64 (8 * i)) 8 = true

variable {r : PointRow} {p : Placement} {base : Addr} {s t : CPU}

def prepared (r : PointRow) (s : CPU) := execute (ops r.proof) s
def frontLog (r : PointRow) (s : CPU) := observations ((ops r.proof).map core) s

theorem Entry.enter (h : Entry r p base s) :
    Path p base s (frontLog r s) (prepared r s) ∧
    Start r p base (prepared r s) ∧ (prepared r s).mem = s.mem := by
  have path := Placed.fragment_replay (linked _ h.profile) h.pc h.code h.exec h.access
  rw [Crypto.AES128CTR.RISCV64.run_core] at path
  obtain ⟨code,exec⟩ := Placed.keeps_code path h.code h.exec
  obtain ⟨src,cur,count,pos,_,mem⟩ := effect r.proof s
  rw [h.idx,h.src,r.source_base] at src
  have dst : (prepared r s).reg 24#5 = (Transcript.dest r).base := by
    rw [prepared,cur,h.cursor,BitVec.add_assoc,← Transcript.dest_base]
    cases r.proof <;> rfl
  refine ⟨path,⟨h.profile,code,exec,?_,src,dst,count,?_,?_⟩,mem⟩
  · rw [prepared,pos,h.pc,BitVec.add_assoc];cases r.proof <;> rfl
  · rw [prepared,src,mem];exact h.read
  · rw [dst,prepared,mem];exact h.write

def out (r : PointRow) (s : CPU) := copies (prepared r s) 6
def events (r : PointRow) (s : CPU) := frontLog r s ++ log (prepared r s) 6

theorem Entry.trace (h : Entry r p base s) (k : Entry r p base t) (v : r.Valid) (sp : s.reg 2 = t.reg 2) :
    events r s = events r t := by
  have eq (u : CPU) : frontLog r u = Crypto.Poly1305.RISCV64.observations (ops r.proof) u := by
    unfold frontLog ops; cases r.proof <;> rfl
  rw [events,events,eq,eq,same_trace _ _ _ (h.pc.trans k.pc.symm) sp,
    h.enter.2.1.trace k.enter.2.1 v 6 le_rfl]

theorem Entry.run (h : Entry r p base s) (v : r.Valid) :
    Path p base s (events r s) (out r s) ∧ Transcript.Copied r s.mem (out r s).mem ∧
    (out r s).pc = base + (if r.proof then 572#64 else 506#64) ∧
    (out r s).reg 24#5 = (Transcript.dest r).base + 48#64 := by
  obtain ⟨front,a,mem⟩ := h.enter
  obtain ⟨last,done,data⟩ := a.run v
  rw [mem] at data
  refine ⟨front.append last,data,?_,?_⟩
  · rw [out,done.pc,if_pos rfl,a.pc,BitVec.add_assoc];cases r.proof <;> rfl
  · rw [out,done.dest,a.dst]

#print axioms Entry.enter
#print axioms Entry.trace
#print axioms Entry.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup
