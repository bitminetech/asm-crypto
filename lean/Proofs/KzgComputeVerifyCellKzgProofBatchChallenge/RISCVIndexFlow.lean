import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexArgs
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
open Crypto.KzgCellIndices.RISCV64 (instructions fetchSuffix)
open Crypto.Kzg.ComputeChallenge.RISCV64 (nested)

structure IndexImage (r : Runtime base b q fixed) : Prop where
  listed : fixed ⟨CallSite.indices.target base,32⟩
  rom : ∀ u, Unaltered fixed r.start u →
    Crypto.Poly1305.RISCV64.loaded instructions (CallSite.indices.target base) u
  executable : ∀ u, Unaltered fixed r.start u →
    CodeGrants instructions (CallSite.indices.target base) u
  placement : ∀ u, Unaltered fixed r.start u →
    ChunkCodePlacement instructions (CallSite.indices.target base) u.mem
  suffix : ∀ u, Unaltered fixed r.start u → ∀ i : Fin fetchSuffix.size,
    u.mem.read8 (CallSite.indices.target base + BitVec.ofNat 64 (byteLength instructions + i.val)) =
      fetchSuffix[i].toBitVec

namespace IndexImage

theorem admit_call (m : IndexImage r) (a : Available r x)
    (pending : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) :
    IndexEntry b q (stack r.start) fixed (CallSite.indices.target base) x.cpu := by
  refine l.indices r.entry pending.work pending.input pending.count m.listed
    (r.image.link _) (m.rom _ a.carried.image) (m.executable _ a.carried.image) (a.rights r.initial)

def resources (m : IndexImage r) (a : Available r x) :
    IndexEntry.Resources b (stack r.start) fixed (base := (CallSite.indices.target base)) x.cpu where
  env := r.env
  event := r.event
  permitted := r.permitted
  machine := x.machine
  board := a.board
  initial := a.agrees
  placement := m.placement _ a.carried.image
  suffix := m.suffix _ a.carried.image
  ram := r.ram

end IndexImage
open IndexImage

structure IndexRun (r : Runtime base b q fixed) (tick : Nat) (x : Point) (es : Trace)
    (y : Point) : Prop where
  image : IndexImage r
  incoming : Available r x
  entry : IndexEntry b q (stack r.start) fixed (CallSite.indices.target base) x.cpu
  actual : IndexEntry.Checked entry r.entry.regions (image.resources incoming) tick es y.cpu
  path : OpSchedule polyInstruction Crypto.Poly1305.RISCV64.Op.width
    Crypto.Poly1305.RISCV64.Op.step Crypto.Poly1305.RISCV64.Op.accesses
    (nested r.env tick entry.grants) 0 x.machine x.cpu es y.machine y.cpu
  agrees : StateAgrees y.machine y.cpu
  system : SystemRegistersAgree x.machine y.machine

namespace IndexRun

theorem execute_checked (m : IndexImage r) (a : Available r x)
    (p : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) (tick : Nat) :
    ∃ y, IndexRun r tick x (IndexEntry.publicTrace b q (CallSite.indices.target base)) y := by
  have h := m.admit_call a p l
  obtain ⟨u,actual⟩ := IndexEntry.execute_checked h r.entry.regions (m.resources a) tick
  obtain ⟨last,path,agrees,system⟩ := actual.path
  exact ⟨⟨u,last⟩,m,a,h,actual,path,agrees,system⟩

variable (h : IndexRun r tick x es y)
include h

theorem carried : Carried b (stack r.start) fixed x.cpu y.cpu := by
  refine ⟨fun p hit => h.actual.keeps p (.inl hit),fun rights => ⟨?_,?_⟩⟩
  · intro p hit
    refine (Crypto.ARM64.Imported.canRead_cells_eq _ _ p 1 ?_).trans (rights.read p hit)
    intro i hi
    have z : i = 0 := by omega
    simpa [z] using h.actual.keeps p hit
  · intro p hit
    refine (Crypto.ARM64.Imported.canWrite_cells_eq _ _ p 1 ?_).trans (rights.write p hit)
    intro i hi
    have z : i = 0 := by omega
    simpa [z] using h.actual.keeps p (.inr hit)

theorem held : HeldFrame r.start b x.cpu y.cpu := by
  refine ⟨fun p hit => h.actual.keeps p (.inr (.inl (r.entry.spill_inside p hit))),
    fun p hit => h.actual.keeps p (.inr (.inr (.inr hit))),?_⟩
  have result := h.actual.result
  exact ⟨result.saved 3#5 (by decide),result.saved 4#5 (by decide)⟩

theorem arrive (p : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) :
    Active r y ∧ Working y.cpu b q q.m ∧ y.cpu.pc = CallSite.indices.link base ∧
      statusWord y.cpu = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number := by
  obtain ⟨pc,word,abi,same⟩ := l.indices_return r.entry h.entry h.actual
  have available : Available r y :=
    ⟨h.incoming.carried.trans h.carried,h.incoming.board.of_system h.system,h.agrees⟩
  exact ⟨⟨available,abi.stack.trans (l.sp.symm.trans l.frame.level)⟩,
    (p.work.resume abi same).1,pc,word⟩

#print axioms execute_checked
#print axioms held
#print axioms arrive
end IndexRun
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
