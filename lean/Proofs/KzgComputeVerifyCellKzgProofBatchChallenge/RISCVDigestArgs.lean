import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVRoute
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHashArguments
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

structure DigestArgs (base : Address) (b : Buffers) (q : Request)
    (entries : Array CellChallenge.Entry) (s : CPU) : Prop where
  input : Transcript.Loaded b q entries s.mem (s.reg 10#5) (s.reg 11#5) (s.reg 12#5)
  pc : AtCall base .hash s
  dest : s.reg 22#5 = b.request.base
  result : s.reg 23#5 = b.challenge

theorem Coupled.digestArgs (c : Coupled (ownership b stk fixed) s u)
    (a : DigestArgs base b q entries s) : DigestArgs base b q entries u := by
  refine ⟨?_,c.pc.trans a.pc,(c.regs _).trans a.dest,(c.regs _).trans a.result⟩
  obtain ⟨_,_,sub⟩ := a.input.ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  simp only [c.regs]
  exact a.input.transport (c.stable a.input.ready)
    (fun p hit => c.cell p (.inr (.inr (.inl (sub p hit)))))

theorem HeldFrame.sizeWord (a : EntryData s b q fixed) (ready : b.Ready q)
    (effect : v.mem = b.sized q u.mem)
    (platform : v.reg 3#5 = u.reg 3#5 ∧ v.reg 4#5 = u.reg 4#5) : HeldFrame s b u v := by
  obtain ⟨valid,_,sub⟩ := ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  refine ⟨?_,?_,platform⟩
  · rw [effect]
    exact write_away _ _ _ valid fun p hit =>
      a.regions.stackStorage p ⟨a.spill_inside p hit.2,sub p hit.1⟩
  · rw [effect]
    exact write_away _ _ _ valid fun p hit => ready.separate p ⟨sub p hit.1,hit.2⟩

namespace DigestArgs

open Crypto.ARM64.Imported (caller_region_read caller_region_write)

structure Grants (s : CPU) (b : Buffers) (q : Request) : Prop where
  first : s.mem.canRead b.request.base 8 = true
  third : s.mem.canRead (b.request.base + 16#64) 8 = true
  write : s.mem.canWrite (b.work q.m q.n).base 8 = true

theorem grants (ctx : IndexMark.Context base b stk fixed s) (ready : b.Ready q) :
    Grants s b q := by
  have req := ready.inside b.request (by simp)
  have read := caller_region_read s.mem b.request req.1
    (fun p hit => ctx.rights.read p (.inr (.inr (.inl (req.2 p hit)))))
  obtain ⟨valid,_,sub⟩ := ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  refine ⟨?_,read 16 8 (by change _ ≤ 56;decide),?_⟩
  · simpa using read 0 8 (by change _ ≤ 56;decide)
  · have write := caller_region_write s.mem _ valid
      (fun p hit => ctx.rights.write p (.inr (.inl (sub p hit)))) 0 8 (by change 0+8 ≤ 8;decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using write

theorem serial (a : EntryData s b q fixed) (h : Working u b q q.m)
    (tr : Transcript b q entries) (pos : Located base .hashArgs u)
    : let v := Block.hashArgs.eval u
      DigestArgs base b q entries v ∧ v.reg 2#5 = u.reg 2#5 ∧ HeldFrame s b u v := by
  have header := h.table.complete
  obtain ⟨pc,level,effect⟩ := hash_arguments u b q header h.dest h.m
  refine ⟨⟨tr.load effect h.payload header,?_,?_,?_⟩,level,
    HeldFrame.sizeWord a h.ready effect.memory ?_⟩
  · apply pc.trans
    unfold Located at pos
    rw [pos,BitVec.add_assoc]
    rfl
  all_goals
    rw [Block.eval,Block.code,hashArgs_effect]
    simp (config := {decide := true}) [hashReady,Crypto.RISCV64.reg_write,reg_advance,reg_put,
      h.dest,h.result]

#print axioms serial
#print axioms Coupled.digestArgs
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
