import Proofs.Secp256k1Sign.RISCVInterleave
import Proofs.Secp256k1PointMul.RISCVPlatform
import Proofs.Secp256k1PointAffine.RISCVPlatform

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (PreservesPointers)

set_option maxRecDepth 60000
set_option maxHeartbeats 36000000

private def targetClear (reg : Reg) (decode : Array UInt8 → Option Op) (bytes : Array UInt8) : Bool :=
  match decode bytes with
  | none => true
  | some op => decide (op.registerTarget ≠ some reg)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 36000000 in
private theorem checked_image (r : Unit) (reg : Reg) (stable : reg = 3#5 ∨ reg = 4#5) :
    (((program 0).bytes r).all (targetClear reg ((program 0).decoder r))) = true := by
  rcases stable with rfl | rfl <;> cases r
  all_goals first | decide +kernel | (rename_i child; cases child <;> decide +kernel)

private theorem image_keeps {base : Addr} (r : Unit) (reg : Reg) (stable : reg = 3#5 ∨ reg = 4#5) :
    (((program base).bytes r).all (targetClear reg ((program base).decoder r))) = true := by
  exact checked_image r reg stable

private theorem decoded_keeps {base : Addr} {r : Unit} {off : Nat} {op : Op} (parsed : (program base).decode r off = some op)
    (reg : Reg) (stable : reg = 3#5 ∨ reg = 4#5) : op.registerTarget ≠ some reg := by
  obtain ⟨site⟩ := (program base).decoded_bytes parsed
  have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have seen := List.all_eq_true.mp (image_keeps r reg stable) _ member
  simpa only [targetClear, site.decoded, decide_eq_true_eq] using seen

theorem parent_pointers {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (program base) s events t) (code : Loaded (program base) s.mem) (reg : Reg)
    (stable : reg = 3#5 ∨ reg = 4#5) : t.reg reg = s.reg reg := by
  induction run with
  | nil => rfl
  | @step s t r op rest fetched grants _ ih =>
    let address := (program base).address r
    let off := (s.pc - address).toNat
    have position : s.pc = address + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj ((Images.fetch_loaded code position (s.pc - address).isLt parsed).symm.trans fetched)
    subst expected
    exact (ih (code.after_step grants)).trans (op.keeps_register s reg (decoded_keeps parsed reg stable))


structure ImagesLoaded (base : Addr) (s : CPU) : Prop where
  parent : Loaded (program base) s.mem
  product : Loaded (PointMul.RISCV64.imagesAt (base + destination .multiply)) s.mem
  inverse : Loaded (PointAffine.RISCV64.imagesAt (base + destination .affine)) s.mem

def SystemFrame (base : Addr) (s t : CPU) : Prop :=
  ImagesLoaded base s → ImagesLoaded base t ∧ PreservesPointers s t

variable {base ev} {s t u : CPU}

theorem SystemFrame.empty : SystemFrame base s s :=
  fun h => ⟨h,fun _ _ => rfl⟩

theorem SystemFrame.join (a : SystemFrame base s u) (b : SystemFrame base u t) : SystemFrame base s t := by
  intro h
  obtain ⟨loaded,p⟩ := a h
  obtain ⟨last,q⟩ := b loaded
  exact ⟨last,fun i hi => (q i hi).trans (p i hi)⟩

theorem ImagesLoaded.transfer (h : ImagesLoaded base s)
    (stable : ∀ q, ((s.mem.perm q).w && !(s.mem.perm q).x) = false → t.mem.cells q = s.mem.cells q) :
    ImagesLoaded base t := by
  have keep {I : Type} {images : Images I} (l : Loaded images s.mem) : Loaded images t.mem := by
    constructor
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (stable _ (l.readOnly r i hi)))).trans (l.bytes r i hi)
    · intro r i hi
      have eq := stable _ (l.readOnly r i hi)
      simpa only [Arm64.Memory.perm,eq] using l.readOnly r i hi
  exact ⟨keep h.parent,keep h.product,keep h.inverse⟩

theorem ImagesLoaded.replay {I : Type} {images : Images I}
    (h : ImagesLoaded base s) (path : Replay images s ev t) : ImagesLoaded base t := by
  induction path with
  | nil => exact h
  | @step s t r op tail _ grant _ ih =>
    exact ih ⟨h.parent.after_step grant,h.product.after_step grant,h.inverse.after_step grant⟩

theorem ImagesLoaded.field {bytes addr} (h : ImagesLoaded base s)
    (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes addr s ev t) : ImagesLoaded base t := by
  induction path with
  | nil => exact h
  | @step s t op events _ grant _ ih => exact ih (h.transfer (fun q => op.protected_cell s q grant))

theorem SystemFrame.parent (p : Replay (program base) s ev t) : SystemFrame base s t :=
  fun h => ⟨h.replay p,parent_pointers p h.parent⟩

theorem SystemFrame.product (p : Replay (PointMul.RISCV64.imagesAt (base + destination .multiply)) s ev t) :
    SystemFrame base s t :=
  fun h => ⟨h.replay p,PointMul.RISCV64.keeps_platform p h.product⟩

theorem SystemFrame.inverse (p : Replay (PointAffine.RISCV64.imagesAt (base + destination .affine)) s ev t) :
    SystemFrame base s t :=
  fun h => ⟨h.replay p,PointAffine.RISCV64.linked_platform p h.inverse⟩

theorem SystemFrame.field {j v b} (p : LeafPath base j s v b) :
    SystemFrame base (scalarEntry j s) (leafOut j s) := by
  intro h
  refine ⟨h.field p.child,?_⟩
  intro r hr
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  have ok : (PointAdd.RISCV64.fieldCode (fieldKind j)).all (fun i => !(i.registerTarget == some r)) = true := by
    rcases hr with rfl | rfl <;> rcases field_kind j with add|mul <;> first | rw [add]; decide +kernel | rw [mul]; decide +kernel
  intro instruction member touches
  have known := List.all_eq_true.mp ok instruction member
  simp [touches] at known

theorem SystemFrame.digest {j c} (p : MacCore base j s c ev t) :
    SystemFrame base (macEntry j s) t := by
  intro h
  refine ⟨h.transfer ?_,p.pointers⟩
  intro q free
  have away : ¬ MacCell (s.reg 2) q := by
    intro hit
    have w := (allPerm_true_iff _ (fun q => q.w && !q.x) _ 1).mp (p.child.write q hit) 0 (by decide)
    simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at w
    exact Bool.false_ne_true (free.symm.trans w)
  rw [p.front.called.memory,p.front.setup.memory]
  exact p.output.kept q (by unfold MacUntouched; unfold MacCell at away; omega)

end Crypto.Secp256k1.Sign.RISCV64
