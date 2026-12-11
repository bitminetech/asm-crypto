import Proofs.Ed25519PointMul.ARM64Workspace
import Proofs.Ed25519PointDouble.ARM64Paired
import Proofs.Ed25519PointAdd.ARM64Paired

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (releaseLocals release_locals addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ChaCha20.ARM64 (execute)
set_option maxRecDepth 16000

private theorem fetchedOpUnique {p q : Program} {m : Arm64.Memory} {pc : Word} {op a : Instr}
    (first : p.fetchMem m pc = some op) (second : q.fetchMem m pc = some a) : op = a := by
  unfold Program.fetchMem at first second
  split at first
  next => contradiction
  next =>
    split at second
    next => contradiction
    next => exact Option.some.inj (first.symm.trans second)

theorem closedPathUnique {Image : Type} {imageAt : Image → Program} {s t u : State} {e f}
    (first : LinkedExecution imageAt s e t) (second : LinkedExecution imageAt s f u)
    (closedT : ∀ k, (imageAt k).fetch t.pc = none)
    (closedU : ∀ k, (imageAt k).fetch u.pc = none) : e = f ∧ t = u := by
  induction first generalizing u f with
  | nil s live =>
    cases second
    · exact ⟨rfl, rfl⟩
    · rename_i op k obs allowed running site fetched rest
      rw [closedT k] at site
      contradiction
  | @step before out op k rest allowed live site fetched path ih =>
    cases second with
    | nil =>
      rw [closedU k] at site
      contradiction
    | @step s2 u2 instr k2 tail allowed2 live2 site2 fetched2 next =>
      have eq := fetchedOpUnique fetched fetched2
      subst instr
      obtain ⟨events, endpoints⟩ := ih next closedT closedU
      exact ⟨congrArg (instructionObservation op before :: ·) events, endpoints⟩

private theorem noFetchBeyond (p : Program) (pc : Word)
    (outside : p.code.length ≤ (pc - p.base).toNat) : p.fetch pc = none := by
  unfold Program.fetch Program.readWordOff
  split <;> try rfl
  split <;> try rfl
  rw [List.drop_eq_nil_iff.mpr outside]
  rfl

private theorem doubleClosed (base : Word) (k : Option DoubleOperation) :
    (PointDouble.ARM64.image (doubleBase base) k).fetch (base + 220#64) = none := by
  apply noFetchBeyond
  cases k with
  | none =>
    have sub : (base + 220#64 - (PointDouble.ARM64.image (doubleBase base) none).base) =
      (220#64 - BitVec.ofNat 64 doubleOffset) := by change _ + _ - (_ + _) = _; bv_omega
    rw [sub]
    change 392 ≤ _
    decide +kernel
  | some op =>
    have baseEq : (PointDouble.ARM64.image (doubleBase base) (some op)).base =
        base + BitVec.ofNat 64 doubleOffset + BitVec.ofNat 64 (PointDouble.ARM64.fieldOffset op) := by cases op <;> rfl
    rw [baseEq]
    have sub : (base + 220#64 - (base + BitVec.ofNat 64 doubleOffset +
        BitVec.ofNat 64 (PointDouble.ARM64.fieldOffset op))) =
        (220#64 - BitVec.ofNat 64 (doubleOffset + PointDouble.ARM64.fieldOffset op)) := by
      rw [BitVec.ofNat_add]
      bv_omega
    rw [sub, show (PointDouble.ARM64.image (doubleBase base) (some op)).code.length =
      (PointDouble.ARM64.childRegion (doubleBase base) op).bytes from
        (PointDouble.ARM64.childrenCode _ op).2]
    cases op
    · change 608 ≤ _; decide +kernel
    · change 84 ≤ _; decide +kernel
    · change 84 ≤ _; decide +kernel

private theorem addClosed (base : Word) (k : Option AddOperation) :
    (PointAdd.ARM64.image (addBase base) k).fetch (base + 236#64) = none := by
  apply noFetchBeyond
  cases k with
  | none =>
    have sub : (base + 236#64 - (PointAdd.ARM64.image (addBase base) none).base) =
      (236#64 - BitVec.ofNat 64 addOffset) := by change _ + _ - (_ + _) = _; bv_omega
    rw [sub]
    change 552 ≤ _
    decide +kernel
  | some op =>
    have baseEq : (PointAdd.ARM64.image (addBase base) (some op)).base =
        base + BitVec.ofNat 64 addOffset + BitVec.ofNat 64 (PointAdd.ARM64.fieldOffset op) := by cases op <;> rfl
    rw [baseEq]
    have sub : (base + 236#64 - (base + BitVec.ofNat 64 addOffset +
        BitVec.ofNat 64 (PointAdd.ARM64.fieldOffset op))) =
        (236#64 - BitVec.ofNat 64 (addOffset + PointAdd.ARM64.fieldOffset op)) := by
      rw [BitVec.ofNat_add]
      bv_omega
    rw [sub, show (PointAdd.ARM64.image (addBase base) (some op)).code.length =
      (PointAdd.ARM64.childRegion (addBase base) op).bytes from
        (PointAdd.ARM64.childrenCode _ op).2]
    cases op
    · change 608 ≤ _; decide +kernel
    · change 84 ≤ _; decide +kernel
    · change 84 ≤ _; decide +kernel

section Double

open PointDouble.ARM64 in
private theorem doublePeerPaths {base : Word} {c d : DoubleCall base} (same : SamePublic c d) :
    ∃ s t e, LinkedExecution (PointDouble.ARM64.image (doubleBase base)) c.cpu e s ∧
      LinkedExecution (PointDouble.ARM64.image (doubleBase base)) d.cpu e t ∧
      s.pc = c.cpu.readReg64 .lr ∧ t.pc = d.cpu.readReg64 .lr := by
  obtain ⟨s, t, events, one, two, ea, eb, za, zb⟩ := pairedPrefix same 14 (by decide)
  obtain ⟨a, sa, _, fa⟩ := returnReplay ea
  obtain ⟨b, sb, _, fb⟩ := returnReplay eb
  have pc := ea.pc.trans eb.pc.symm
  have sp : s.sp = t.sp := ea.stack.trans ((congrArg (· - 480#64) same.stack).trans eb.stack.symm)
  have h : a = b := by
    rw [fa, fb, returnPublicShape ea (za (by decide)), returnPublicShape eb (zb (by decide)), addImm,
      sp_immediate_observation_eq .ADD 384#12 false _ _ pc sp, pc, sp, same.link]
  rw [← h] at sb
  exact ⟨_, _, _, one.append sa, two.append sb, (returnRegisters ea (za (by decide))).1,
    (returnRegisters eb (zb (by decide))).1⟩

theorem doublePaired {base : Word} {c d : DoubleCall base} {s t : State} {e f}
    (same : PointDouble.ARM64.SamePublic c d) (link : c.cpu.readReg64 .lr = base + 220#64)
    (one : LinkedExecution (PointDouble.ARM64.image (doubleBase base)) c.cpu e s)
    (two : LinkedExecution (PointDouble.ARM64.image (doubleBase base)) d.cpu f t)
    (first : s.pc = c.cpu.readReg64 .lr) (second : t.pc = d.cpu.readReg64 .lr) : e = f := by
  obtain ⟨a, b, common, pa, pb, xa, xb⟩ := doublePeerPaths same
  have full (x : State) (hx : x.pc = base + 220#64) (k : Option DoubleOperation) :
      (PointDouble.ARM64.image (doubleBase base) k).fetch x.pc = none := by rw [hx]; exact doubleClosed base k
  have other := same.link.symm.trans link
  exact (closedPathUnique one pa (full s (first.trans link)) (full a (xa.trans link))).1.trans
    (closedPathUnique pb two (full b (xb.trans other)) (full t (second.trans other))).1

end Double

open PointAdd.ARM64 in
private theorem addPeerPaths {base : Word} {c d : AddCall base} (same : SamePublic c d) :
    ∃ s t e, LinkedExecution (PointAdd.ARM64.image (addBase base)) c.cpu e s ∧
      LinkedExecution (PointAdd.ARM64.image (addBase base)) d.cpu e t ∧
      s.pc = c.cpu.readReg64 .lr ∧ t.pc = d.cpu.readReg64 .lr := by
  obtain ⟨s, t, events, one, two, ea, eb, za, zb⟩ := pairedPrefix same 18 (by decide)
  obtain ⟨a, sa, _, fa⟩ := returnReplay ea
  obtain ⟨b, sb, _, fb⟩ := returnReplay eb
  have pc := ea.pc.trans eb.pc.symm
  have sp : s.sp = t.sp := ea.stack.trans ((congrArg (· - 672#64) same.stack).trans eb.stack.symm)
  have h : a = b := by
    rw [fa, fb, returnPublicShape ea (za (by decide)), returnPublicShape eb (zb (by decide)), addImm,
      sp_immediate_observation_eq .ADD 576#12 false _ _ pc sp, pc, sp, same.link]
  rw [← h] at sb
  exact ⟨_, _, _, one.append sa, two.append sb, (returnRegisters ea (za (by decide))).1,
    (returnRegisters eb (zb (by decide))).1⟩

theorem addPaired {base : Word} {c d : AddCall base} {s t : State} {e f}
    (same : PointAdd.ARM64.SamePublic c d) (link : c.cpu.readReg64 .lr = base + 236#64)
    (one : LinkedExecution (PointAdd.ARM64.image (addBase base)) c.cpu e s)
    (two : LinkedExecution (PointAdd.ARM64.image (addBase base)) d.cpu f t)
    (first : s.pc = c.cpu.readReg64 .lr) (second : t.pc = d.cpu.readReg64 .lr) : e = f := by
  obtain ⟨a, b, common, pa, pb, xa, xb⟩ := addPeerPaths same
  have full (x : State) (hx : x.pc = base + 236#64) (k : Option AddOperation) :
      (PointAdd.ARM64.image (addBase base) k).fetch x.pc = none := by rw [hx]; exact addClosed base k
  have other := same.link.symm.trans link
  exact (closedPathUnique one pa (full s (first.trans link)) (full a (xa.trans link))).1.trans
    (closedPathUnique pb two (full b (xb.trans other)) (full t (second.trans other))).1

end Crypto.Ed25519.PointMul.ARM64
