import Proofs.KzgVerifyCellKzgProofBatch.Layout
import Proofs.KzgVerifyCellKzgProofBatch.Outcome
import Proofs.KzgRecoverCellsAndKzgProofs.Examples

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Examples

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack)
open Crypto.KzgCellIndices (encodeIndex)
open Crypto.Reference.KzgCellIndices
open EthLib.Cryptography.Kzg (TrustedSetup KZGCommitment KZGProof CosetEvals Bytes48
  bytesToKzgCommitment bytesToKzgProof validateKzgG1 cellToCosetEvals)
open EthLib.Cryptography.Kzg.Constants (G1_POINT_AT_INFINITY)
open RecoverCellsAndKzgProofs.Examples (zeroCell zero_parsed)
open BatchResult (required)

def layout : Layout :=
  ⟨0x100000,⟨⟨0x300000,8192⟩,32⟩,⟨⟨0x310000,2048⟩,40⟩,
    ⟨⟨0x320000,327680⟩,48⟩,⟨⟨0x380000,8192⟩,56⟩,0x400000,0x800000⟩

def arm : Stack := ⟨0x900000,240,0,3856⟩
def x86 : Stack := ⟨0x900008,248,8,3688⟩
def riscv : Stack := ⟨0x900000,288,0,3776⟩

private theorem before {l r : Region} (h : l.base.toNat + l.bytes ≤ r.base.toNat) :
    l.Disjoint r := by
  rintro q ⟨⟨_,hi⟩,lo,_⟩
  exact Nat.not_lt.mpr (h.trans lo) hi

private theorem after {l r : Region} (h : r.base.toNat + r.bytes ≤ l.base.toNat) :
    l.Disjoint r := fun q hit => before h q ⟨hit.2,hit.1⟩

local instance (r : Region) : Decidable r.Valid := by unfold Region.Valid; infer_instance
local instance (k : Stack) : Decidable k.fits := by unfold Stack.fits; infer_instance

structure Size (v : Input) : Prop where
  commitments : v.commitments.size ≤ 129
  indices : v.indices.length ≤ 129
  cells : v.cells.size ≤ 129
  proofs : v.proofs.size ≤ 129
  header : 8 ≤ v.capacity
  scratch : v.capacity ≤ required 129

variable {v : Input}

theorem valid (h : Size v) : layout.Valid v := by
  obtain ⟨c,i,e,p,lo,hi⟩ := h
  change v.capacity ≤ 3153920 at hi
  refine ⟨by decide,by decide,
    ⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    ?_,lo,by omega,by decide,by decide,by decide,before ?_,?_⟩
  · change 32 + 48 * v.commitments.size ≤ 8192
    omega
  · change 40 + 8 * v.indices.length ≤ 2048
    omega
  · change 48 + 2048 * v.cells.size ≤ 327680
    omega
  · change 56 + 48 * v.proofs.size ≤ 8192
    omega
  · change 4194304 + v.capacity ≤ 2^64
    omega
  · change 4194304 + v.capacity ≤ 8388608
    omega
  · intro j
    cases j <;> exact ⟨before (by change _ ≤ 4194304; decide),before (by decide)⟩

private theorem space (h : Size v) {k : Stack} (fit : k.fits)
    (sep : 8388616 ≤ k.full.base.toNat) : layout.Space v k := by
  have hi : v.capacity ≤ 3153920 := h.scratch
  refine ⟨valid h,fit,?_,?_,after sep⟩
  · intro j
    apply after
    apply Nat.le_trans _ sep
    cases j <;> decide
  · apply after
    apply Nat.le_trans _ sep
    change 4194304 + v.capacity ≤ 8388616
    omega

theorem frames (h : Size v) :
    layout.Space v arm ∧ layout.Space v x86 ∧ layout.Space v riscv :=
  ⟨space h (by decide) (by decide),space h (by decide) (by decide),space h (by decide) (by decide)⟩

def repeated (setup : TrustedSetup) (n : Nat) : Input :=
  ⟨setup,Array.replicate n G1_POINT_AT_INFINITY,List.replicate n (encodeIndex 0),
    Array.replicate n zeroCell,Array.replicate n G1_POINT_AT_INFINITY,required n⟩

private theorem first {n : Nat} {p : Bytes48 × Nat}
    (mem : p ∈ (Array.replicate n G1_POINT_AT_INFINITY).zipIdx) : p.1 = G1_POINT_AT_INFINITY := by
  obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem mem
  simp

theorem parsed (setup : TrustedSetup) (n : Nat) :
    ∃ cs es ps, Parsed (repeated setup n) cs es ps := by
  have cs : ∃ cs, (Array.replicate n G1_POINT_AT_INFINITY).zipIdx.mapM readCommitment = .ok cs := by
    apply BatchImages.CellParsing.complete
    rintro ⟨b,i⟩ mem
    have eq : b = G1_POINT_AT_INFINITY := first mem
    rw [eq]
    simp only [readCommitment,bytesToKzgCommitment,validateKzgG1,beq_self_eq_true,if_true]
    exact ⟨_,rfl⟩
  have ps : ∃ ps, (Array.replicate n G1_POINT_AT_INFINITY).zipIdx.mapM readProof = .ok ps := by
    apply BatchImages.CellParsing.complete
    rintro ⟨b,i⟩ mem
    have eq : b = G1_POINT_AT_INFINITY := first mem
    rw [eq]
    simp only [readProof,bytesToKzgProof,validateKzgG1,beq_self_eq_true,if_true]
    exact ⟨_,rfl⟩
  have es : ∃ es, (Array.replicate n zeroCell).mapM cellToCosetEvals = .ok es := by
    apply BatchImages.CellParsing.complete
    intro c hc
    rw [(Array.mem_replicate.mp hc).2]
    exact zero_parsed
  obtain ⟨xs,c⟩ := cs
  obtain ⟨ys,e⟩ := es
  obtain ⟨zs,p⟩ := ps
  refine ⟨xs,ys,zs,⟨?_,?_,?_,?_,?_⟩,c,e,p⟩
  · simp [repeated]
  · simp [repeated]
  · simp [repeated]
  · simp [repeated]
  · simp [repeated,check,cellsPerExtendedBlob]

theorem success (setup : TrustedSetup) (n : Nat) (bound : n ≤ 129) :
    let v := repeated setup n
    layout.Space v arm ∧ layout.Space v x86 ∧ layout.Space v riscv ∧
    ∃ result, reference v = (0,some result) := by
  have size : Size (repeated setup n) := by
    constructor <;> simp [repeated,required,bound] <;> omega
  obtain ⟨a,x,r⟩ := frames size
  obtain ⟨_,_,_,ok⟩ := parsed setup n
  obtain ⟨b,h,_⟩ := ok.pairing
  exact ⟨a,x,r,b,h⟩

#print axioms valid
#print axioms frames
#print axioms parsed
#print axioms success
end Crypto.Kzg.VerifyCellKzgProofBatch.Examples
