import Proofs.BlsG2Mul.Infinity
import Proofs.BlsG2Mul.ARMInfinityInit
import Proofs.BlsG2Add.ARMResources

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Mul.ARM64

open Arm64 (State Memory)
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG1Mul.ARM64 (one_frame pool destination one_memory)
open Crypto.BlsG1Neg.ARM64 (WordGrants copyRegion)
open Crypto.BlsG2Add (wordAt)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite writeWords_canRead)

def oneRegion (base : Word) : Region := ⟨base + 40032#64,48⟩

theorem add_pool (base : Word) : Crypto.BlsG2Add.ARM64.oneRegion (addBase base) = oneRegion base := by
  unfold Crypto.BlsG2Add.ARM64.oneRegion oneRegion addBase
  rw [BitVec.add_assoc]
  rfl

namespace InitSite

def target (k : InitSite) (s : State) := destination s k.dst

structure Ready (k : InitSite) (base : Word) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 k.pos
  valid : (pointRegion (k.target s)).Valid
  pool : (oneRegion base).Valid
  apart : (pointRegion (k.target s)).Disjoint (oneRegion base)
  reads : ∀ i < 6, s.mem.canRead ((oneRegion base).base + BitVec.ofNat 64 (8 * i)) 8 = true
  writes : ∀ i < 36, s.mem.canWrite (k.target s + BitVec.ofNat 64 (8 * i)) 8 = true

private theorem segment {k : InitSite} {base : Word} {s : State} (r : k.Ready base s)
    (off : Nat) (h : off+48 ≤ 288) :
    (copyRegion (k.target s + BitVec.ofNat 64 off) 3).Valid ∧
    (oneRegion base).Disjoint (copyRegion (k.target s + BitVec.ofNat 64 off) 3) :=
  ⟨slice_valid _ off 48 r.valid h (by decide),fun p hit => r.apart p
    ⟨slice_inside _ off 48 r.valid h (by decide) p hit.2,hit.1⟩⟩

theorem memory {k : InitSite} {base : Word} {s : State} (r : k.Ready base s) :
    k.Grants s ∧ (k.done s).mem = initialized s.mem (k.target s) (oneRegion base).base := by
  let d := k.target s
  let one := (oneRegion base).base
  let b := k.realX s
  let c := k.initX s
  let e := k.realY s
  have px : pool s k.delta = one := by
    unfold pool
    rw [r.pc,BitVec.add_assoc,BitVec.add_assoc]
    cases k <;> rfl
  have g1 : WordGrants s.mem (pool s k.delta) (destination s k.dst) 6 := by
    rw [px]
    exact fun i hi => ⟨r.reads i hi,r.writes i (by omega)⟩
  have x := one_frame s k.delta k.dst g1
  have seg := segment r 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at seg
  have first : b.mem = writeWords s.mem d (wordAt s.mem one) 6 := by
    rw [← px]
    exact one_memory s _ _ (px.symm ▸ r.pool) seg.1 (by rw [px]; exact seg.2) g1
  have dx : destination b (k.dst+48) = d+48#64 := by
    have sp : b.sp = s.sp := x.1
    unfold destination
    rw [sp]; unfold d target destination; rw [BitVec.add_assoc]
    cases k <;> rfl
  have g2 : ∀ i : Fin 6, b.mem.canWrite (destination b (k.dst+48) + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    intro i
    rw [dx,first,writeWords_canWrite,BitVec.add_assoc,show 48#64 = BitVec.ofNat 64 (8*6) from rfl,
        ← BitVec.ofNat_add,← Nat.mul_add]
    exact r.writes (6 + i.val) (by omega)
  have a := BlsG1Mul.ARM64.zero_output b (k.dst+48) g2
  have imag : c.mem = writeWords b.mem (d+48#64) (fun _ => 0) 6 := by
    rw [← dx]
    exact a.memory
  have csp : c.sp = s.sp := a.stack.trans x.1
  have cpc : c.pc = s.pc+52#64 := by
    have bpc : b.pc = s.pc+36#64 := x.2.2
    exact a.pc.trans (by rw [bpc,BitVec.add_assoc]; rfl)
  have py : pool c k.deltaY = one := by
    unfold pool
    rw [cpc,r.pc]
    simp only [BitVec.add_assoc]
    cases k <;> rfl
  have dy : destination c (k.dst+96) = d+96#64 := by
    unfold destination
    rw [csp]; unfold d target destination; rw [BitVec.add_assoc]
    cases k <;> rfl
  have g3 : WordGrants c.mem (pool c k.deltaY) (destination c (k.dst+96)) 6 := by
    rw [py,dy,imag,first]
    intro i hi
    refine ⟨writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (r.reads i hi)),?_⟩
    rw [writeWords_canWrite,writeWords_canWrite,BitVec.add_assoc,
      show 96#64 = BitVec.ofNat 64 (8*12) from rfl,← BitVec.ofNat_add,← Nat.mul_add]
    exact r.writes (12 + i) (by omega)
  have y := one_frame c k.deltaY (k.dst+96) g3
  have segY := segment r 96 (by decide)
  have second : e.mem = writeWords c.mem (d+96#64) (wordAt c.mem one) 6 := by
    rw [← dy,← py]
    exact one_memory c _ _ (by rw [py]; exact r.pool) (by rw [dy]; exact segY.1)
      (by rw [py,dy]; exact segY.2) g3
  have dz : destination e (k.dst+144) = d+144#64 := by
    have sp : e.sp = s.sp := y.1.trans csp
    unfold destination
    rw [sp]; unfold d target destination; rw [BitVec.add_assoc]
    cases k <;> rfl
  have g4 : ∀ i : Fin 18, e.mem.canWrite (destination e (k.dst+144) + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    intro i
    rw [dz,second,imag,first,writeWords_canWrite,writeWords_canWrite,writeWords_canWrite,BitVec.add_assoc,
      show 144#64 = BitVec.ofNat 64 (8*18) from rfl,← BitVec.ofNat_add,← Nat.mul_add]
    exact r.writes (18 + i.val) (by omega)
  refine ⟨⟨g1,g2,g3,g4⟩,init_memory r.valid r.pool r.apart first imag second ?_⟩
  change _ = writeWords e.mem (d+144#64) _ _
  rw [← dz]
  exact (zero_output e _ g4).memory

#print axioms memory
end InitSite
end Crypto.BlsG2Mul.ARM64
