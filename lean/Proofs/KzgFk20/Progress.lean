import Proofs.KzgFk20.Headers
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
namespace Crypto.Kzg.Fk20

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (pointSlot HasPoint same_point)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1)

variable {r : Request} {st : TrustedSetup} {m n u t a b : Arm64.Memory}
  {f : Stack} {i e : Nat} {p : Address} {w : Address → Prop}

/-- Cell agreement on the live caller regions, excluding the explicit write set. -/
def Keeps (r : Request) (m n : Arm64.Memory) (writes : Address → Prop) : Prop :=
  ∀ p, r.live p → ¬writes p → n.cells p = m.cells p

def Still (r : Request) (m n : Arm64.Memory) : Prop := ∀ p, r.live p → n.cells p = m.cells p

theorem ReturnFrame.keeps (h : ReturnFrame r f m n w) (l : Layout r f) : Keeps r m n w :=
  fun p hp => h.outside p (mt (l.child p) (l.apart p hp))

theorem Still.of_stack (l : Layout r f) (h : BatchInverse.Outside f.area m n) :
    Still r m n := fun p hp => h p (l.apart p hp)

theorem Still.trans (h : Still r m n) (g : Still r n t) : Still r m t :=
  fun p hp => (g p hp).trans (h p hp)

theorem Still.fixed (h : Still r m n) : Fixed r m n := fun p hp => h p (.inl hp)

theorem Keeps.fixed (h : Keeps r m n w) (v : r.Valid) (sub : ∀ p, w p → r.writable p) :
    Fixed r m n := fun p hp => h p (.inl hp) (mt (sub p) (v.fixed _ hp))

theorem Keeps.cells (h : Keeps r n t w) (v : r.Valid) (c : Cells r m n)
    (sub : ∀ p, w p → r.scratch.Contains p ∨ r.out.Contains p) : Cells r m t := by
  apply c.keep v
  intro p hp
  exact h p (.inr (.inr (.inl hp))) (fun a => (sub p a).elim
    (fun x => v.scratchOutput p ⟨x,hp⟩) (fun x => v.apart p ⟨hp,x⟩))

theorem Still.cells (h : Still r n t) (v : r.Valid) (c : Cells r m n) : Cells r m t :=
  c.keep v (fun p hp => h p (.inr (.inr (.inl hp))))

structure Building (r : Request) (st : TrustedSetup) (m n : Arm64.Memory) (e : Nat) : Prop where
  fixed : Fixed r m n
  output : Cells r m n
  points : Prefix r st m n e

theorem Building.move (h : Building r st m n e) (v : r.Valid) (he : e ≤ 128)
    (same : Still r n t) : Building r st m t e :=
  ⟨h.fixed.trans same.fixed,same.cells v h.output,
   h.points.keep v he (fun i hi p hp =>
    same p (.inr (.inl (v.points_inside p (v.point_inside (hi.trans_le he) p hp)))))⟩

theorem Building.preserve (h : Building r st m n e) (v : r.Valid) (he : e ≤ 128)
    (same : Keeps r n t w) (sub : ∀ p, w p → r.scratch.Contains p)
    (apart : ∀ i, i < e → ∀ p, (pointSlot r.points i).Contains p → ¬w p) :
    Building r st m t e :=
  ⟨h.fixed.trans (same.fixed v (fun p hp => .inl (sub p hp))),
    same.cells v h.output (fun p hp => .inl (sub p hp)),
    h.points.keep v he (fun i hi p hp =>
      same p (.inr (.inl (v.points_inside p (v.point_inside (hi.trans_le he) p hp)))) (apart i hi p hp))⟩

theorem Building.marked (h : Building r st m n e) (l : Layout r f) (he : e < 63)
    (stable : BatchInverse.Outside f.callee (mark r e n) t) : Building r st m t e := by
  refine h.preserve l.valid (by omega) ((l.marked e stable).keeps l) (l.headers e) ?_
  intro i hi p hp x
  have pt := l.valid.point_inside (by omega : i < 128) p hp
  exact x.elim (fun y => l.valid.points_length p ⟨pt,y⟩) (fun y => l.valid.points_arena e p ⟨pt,y⟩)

theorem Building.linear (h : Building r st m n e) (l : Layout r f) (he : e < 63)
    (input : r.Inputs st m) {code : BitVec 64}
    (same : Keeps r n t (r.combination e).writable)
    (result : (r.combination e).Result n t code) : Building r st m t (e+1) := by
  have z := h.preserve l.valid (by omega) same (fun _ => l.linear_write he)
    (fun i hi p hp x => x.elim (fun y => l.valid.points_arena e p
      ⟨l.valid.point_inside (by omega : i < 128) p hp,y⟩)
      (fun y => point_apart l.valid hi (by omega) p ⟨hp,y⟩))
  exact ⟨z.fixed,z.output,z.points.linear l.valid he h.fixed input result⟩

theorem Building.zero (h : Building r st m n e) (v : r.Valid) (lo : 63 ≤ e) (he : e < 128)
    (same : Keeps r n t (pointSlot r.points e).Contains)
    (loaded : Crypto.BlsG1Mul.Standard.RISCV64.InfinityLoaded t (pointSlot r.points e).base) :
    Building r st m t (e+1) := by
  have z := h.preserve v he.le same (fun p hp => v.points_inside p (v.point_inside he p hp))
    (fun _ hi p hp x => point_apart v hi he p ⟨hp,x⟩)
  exact ⟨z.fixed,z.output,z.points.zero lo loaded⟩

theorem Building.table (h : Building r st m n 128) (v : r.Valid)
    (same : Keeps r n t r.roots.Contains) : Building r st m t 128 :=
  h.preserve v (by decide) same v.roots_inside
    (fun _ hi p hp x => v.points_roots p ⟨v.point_inside hi p hp,x⟩)

structure Encoding (r : Request) (st : TrustedSetup) (m u n : Arm64.Memory) (e : Nat) : Prop where
  ready : Ready r st m u
  output : Cells r m n
  points : Retained r u n
  proofs : Written r u n e

theorem Encoding.start (h : Ready r st m n) (output : Cells r m n) : Encoding r st m n n 0 :=
  ⟨h,output,fun _ _ => rfl,fun _ hi => by omega⟩

theorem Encoding.move (h : Encoding r st m u n e) (v : r.Valid) (he : e ≤ 128)
    (same : Still r n t) : Encoding r st m u t e :=
  ⟨h.ready,same.cells v h.output,h.points.keep v (fun p hp => same p (.inr (.inl (v.points_inside p hp)))),
    h.proofs.keep v he (fun i hi p hp => same p (.inr (.inr (.inr (v.proof_inside (hi.trans_le he) p hp)))))⟩

theorem Encoding.canonical (h : Encoding r st m u n e) (he : e < 128) :
    Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint n (pointSlot r.points e).base) := by
  rw [h.points e he]
  exact h.ready.valid e he

theorem Encoding.step (h : Encoding r st m u n e) (v : r.Valid) (he : e < 128)
    (same : Keeps r n t (proofSlot r.out e).Contains)
    (next : (Crypto.BlsFpNeg.ARM64.readWords t (proofSlot r.out e).base).bytes =
      Crypto.BlsG1Compress.reference (Crypto.BlsG1Double.readPoint n (pointSlot r.points e).base)) :
    Encoding r st m u t (e+1) :=
  ⟨h.ready,same.cells v h.output (fun p hp => .inr (v.proof_inside he p hp)),
    h.points.keep v (fun p hp => same p (.inr (.inl (v.points_inside p hp)))
      (fun x => v.scratchOut p ⟨v.points_inside p hp,v.proof_inside he p x⟩)),
    (h.proofs.keep v he.le (fun i hi p hp => same p
      (.inr (.inr (.inr (v.proof_inside (hi.trans he) p hp))))
      (fun x => proof_apart v hi he p ⟨hp,x⟩))).step h.points he next⟩

theorem Encoding.finish (h : Encoding r st m u t 128) : r.Result st m t :=
  h.proofs.finish h.ready h.output

#print axioms Building.linear
#print axioms Encoding.step
end Crypto.Kzg.Fk20
