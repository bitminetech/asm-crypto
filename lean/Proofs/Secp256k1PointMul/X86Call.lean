import Proofs.Secp256k1PointMul.X86ChildFrame
import Reference.Secp256k1PointMul

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PointAdd (Montgomery)

set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

abbrev residues := PointAdd.X86_64.residues

def accumulator (s : Cpu) : PointAdd.Point Nat := PointAdd.X86_64.pointAt s (s.regs.get .rsp)
def alternate (s : Cpu) : PointAdd.Point Nat := PointAdd.X86_64.pointAt s (s.regs.get .rsp + 96#64)
def copiedBase (s : Cpu) : PointAdd.Point Nat := PointAdd.X86_64.pointAt s (s.regs.get .rsp + 192#64)

def Child.callerTrace (c : Child) (s : Cpu) : List Event :=
  parentTrace c.arguments s ++ [((c.prepared s).rip, c.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]

theorem Child.arguments_granted (c : Child) (a : Authority) (s : Cpu) :
    DataGrants a c.arguments s := by
  cases c
  · rw [Child.arguments, argument_code.1]
    exact ⟨⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩, trivial⟩
  · rw [Child.arguments, argument_code.2]
    exact ⟨⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩, trivial⟩

theorem point_stable {s t : Cpu} {r : Region} (valid : r.Valid) (len : r.bytes = 96)
    (frame : ∀ p, r.Contains p → t.mem.read p = s.mem.read p) :
    PointAdd.X86_64.pointAt t r.base = PointAdd.X86_64.pointAt s r.base := by
  have same p (hit : r.Contains p) : (byteView t.mem).cells p = (byteView s.mem).cells p := by
    simp [byteView, Arm64.Memory.ofFn, frame p hit]
  have a := read_limbs_on valid same 0 (by rw [len] <;> decide)
  have b := read_limbs_on valid same 32 (by rw [len] <;> decide)
  have c := read_limbs_on valid same 64 (by rw [len] <;> decide)
  unfold PointAdd.X86_64.pointAt
  simp only [BitVec.add_zero] at a
  rw [a, b, c]

theorem Child.preserves_first {base : Val} {a : Authority} {s t : Cpu} {c : Child}
    (w : Work base a s) (e : ChildEntered c base s t) :
    PointAdd.X86_64.pointAt t (t.regs.get .rdi) = (match c with | .double => accumulator s | .add => alternate s) := by
  have g := Child.geometry c w e
  have apart : (linkSlot s).Disjoint (firstSlot c s) :=
    regionSlices_disjoint _ 560 8 (568 + c.inputOff) 96 w.readable.valid (by omega) (by cases c <;> change _ ≤ 856 <;> decide)
  have kept := point_stable g.input.valid rfl
    (fun p hit => Child.keeps_push w e p (fun link => apart p ⟨link, hit⟩))
  have address : (firstSlot c s).base = t.regs.get .rdi := congrArg Region.base (firstSlot_address e)
  rw [address] at kept
  rw [e.first] at kept ⊢
  cases c <;> simpa [Child.inOffset, alternate, accumulator] using kept

theorem Child.preserves_second {base : Val} {a : Authority} {s t : Cpu}
    (w : Work base a s) (e : ChildEntered .add base s t) :
    PointAdd.X86_64.pointAt t (t.regs.get .rsi) = copiedBase s := by
  have g := Child.geometry .add w e
  have apart : (linkSlot s).Disjoint (secondSlot s) :=
    regionSlices_disjoint _ 560 8 760 96 w.readable.valid (by decide) (by change 856 ≤ 856; decide)
  have kept := point_stable g.second.valid rfl
    (fun p hit => Child.keeps_push w e p (fun link => apart p ⟨link, hit⟩))
  have address : (secondSlot s).base = t.regs.get .rsi := congrArg Region.base (secondSlot_address e)
  rw [address] at kept
  unfold copiedBase
  rw [← e.second rfl]
  exact kept

structure Returned (base : Val) (c : Child) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (c.site + 5)
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  scalar : t.regs.get .rbp = s.regs.get .rbp
  index : t.regs.get .r12 = s.regs.get .r12
  pool : t.regs.get .r15 = s.regs.get .r15
  live : t.ms = none
  outside : ∀ p, ¬(frameSlot c s).Contains p → ¬(linkSlot s).Contains p →
    ¬(resultSlot c s).Contains p → t.mem.read p = s.mem.read p

structure AddData (base : Val) (a : Authority) (entry tail : Cpu) : Prop where
  invocation : PointAdd.X86_64.Invocation (addBase base) a entry
  grants : PointAdd.X86_64.ArithmeticGrants (addBase base) a (List.finRange 33) (PointAdd.X86_64.loadPoint entry)
  arithmetic : PointAdd.X86_64.CallSequence (addBase base) a (List.finRange 33) (PointAdd.X86_64.loadPoint entry) tail
  exit : tail.rip = addBase base + 1241#64
  live : tail.ms = none
  returnedLive : (PointAdd.X86_64.closeFrame (PointAdd.X86_64.storePoint tail)).ms = none

structure DoubleData (base : Val) (a : Authority) (entry tail : Cpu) : Prop where
  invocation : PointDouble.X86_64.Invocation (doubleBase base) a entry
  grants : PointDouble.X86_64.ArithmeticGrants (doubleBase base) a (List.finRange 18) (PointDouble.X86_64.loadPoint entry)
  arithmetic : PointDouble.X86_64.CallSequence (doubleBase base) a (List.finRange 18) (PointDouble.X86_64.loadPoint entry) tail
  exit : tail.rip = doubleBase base + 647#64
  live : tail.ms = none
  returnedLive : (PointDouble.X86_64.closeFrame (PointDouble.X86_64.storePoint tail)).ms = none

theorem Work.run_add {base : Val} {a : Authority} {s : Cpu} (w : Work base a s) (p q : Point)
    (pc : s.rip = base + 300#64) (raw : alternate s = residues p) (other : copiedBase s = residues q) :
    ∃ t last, LinkedReplay (family base) a s
        (Child.add.callerTrace s ++ PointAdd.X86_64.invocationTrace (Child.add.entered s) last) t ∧
      Returned base .add s t ∧ accumulator t = residues (PointAdd.reference p q) ∧
      ∃ allowed, AddData base allowed (Child.add.entered s) last := by
  let entry := Child.add.entered s
  have e : ChildEntered .add base s entry := Child.add.entry pc w.live (w.addr 512 (by decide))
  have head := Child.add.replay pc w (Child.add.arguments_granted a s) (Child.call_permissions w)
  have c := w.invoke_add e head
  have first := (Child.preserves_first w e).trans raw
  have second := (Child.preserves_second w e).trans other
  obtain ⟨last, grants, arith, tailPC, tailLive, path, result⟩ := PointAdd.X86_64.execute_invocation entry p q (limit_add c) first second
  have called := embed_add (base := base) path
  have stack := result.stack
  rw [e.stack, BitVec.sub_add_cancel] at stack
  refine ⟨_, last, head.append (widen called), ⟨result.returns.trans e.link, stack,
    (result.restored 0).trans e.output, (result.restored 1).trans e.scalar,
    (result.restored 2).trans e.index, (result.restored 5).trans e.pool, result.running, ?_⟩, ?_, ⟨_, limit_add c, grants, arith, tailPC, tailLive, result.running⟩⟩
  · intro p below noLink noResult
    have spill : ¬(PointAdd.X86_64.reserved entry).Contains p := by
      intro hit
      have frame := PointAdd.X86_64.stack_in_frame entry c.frameValid p hit
      exact below ((frameSlot_address e).symm ▸ frame)
    have output : ¬(PointAdd.X86_64.outputBuffer entry).Contains p := by
      intro hit
      exact noResult ((resultSlot_address e).symm ▸ hit)
    exact (called.keeps_unwritable p (fun h => h.2.elim spill output)).trans
      (Child.keeps_push w e p noLink)
  · unfold accumulator
    rw [stack]
    have dest : entry.regs.get .rdx = s.regs.get .rsp + 0#64 := e.result
    rw [← BitVec.add_zero (s.regs.get .rsp), ← dest]
    exact result.value

theorem Work.run_double {base : Val} {a : Authority} {s : Cpu} (w : Work base a s) (p : Point)
    (pc : s.rip = base + 286#64) (raw : accumulator s = residues p) :
    ∃ t last, LinkedReplay (family base) a s
        (Child.double.callerTrace s ++ PointDouble.X86_64.invocationTrace (Child.double.entered s) last) t ∧
      Returned base .double s t ∧ alternate t = residues (double p) ∧
      ∃ allowed, DoubleData base allowed (Child.double.entered s) last := by
  let entry := Child.double.entered s
  let p' : PointDouble.Point Montgomery := ⟨p.x, p.y, p.z⟩
  have e : ChildEntered .double base s entry := Child.double.entry pc w.live (w.addr 1920 (by decide))
  have head := Child.double.replay pc w (Child.double.arguments_granted a s) (Child.call_permissions w)
  have c := w.invoke_double e head
  let convert := fun (p : PointAdd.Point Nat) => (⟨p.x, p.y, p.z⟩ : PointDouble.Point Nat)
  have first : PointDouble.X86_64.pointAt entry (entry.regs.get .rdi) = PointDouble.X86_64.residues p' :=
    by simpa only [convert, p', PointAdd.X86_64.pointAt, PointDouble.X86_64.pointAt,
       PointAdd.X86_64.residues, PointDouble.X86_64.residues] using
      congrArg convert ((Child.preserves_first w e).trans raw)
  obtain ⟨last, grants, arith, tailPC, tailLive, path, result⟩ := PointDouble.X86_64.execute_invocation entry p' (limit_double c) first
  have called := embed_double (base := base) path
  have stack := result.stack
  rw [e.stack, BitVec.sub_add_cancel] at stack
  refine ⟨_, last, head.append (widen called), ⟨result.returns.trans e.link, stack,
    (result.restored 0).trans e.output, (result.restored 1).trans e.scalar,
    (result.restored 2).trans e.index, (result.restored 5).trans e.pool, result.running, ?_⟩, ?_, ⟨_, limit_double c, grants, arith, tailPC, tailLive, result.running⟩⟩
  · intro p below noLink noResult
    have spill : ¬(PointDouble.X86_64.reserved entry).Contains p := by
      intro hit
      have frame := PointDouble.X86_64.stack_in_frame entry c.frameValid p hit
      exact below ((frameSlot_address e).symm ▸ frame)
    have output : ¬(PointDouble.X86_64.outputBuffer entry).Contains p := by
      intro hit
      exact noResult ((resultSlot_address e).symm ▸ hit)
    exact (called.keeps_unwritable p (fun h => h.2.elim spill output)).trans
      (Child.keeps_push w e p noLink)
  · have value := congrArg (fun p : PointDouble.Point Nat => (⟨p.x,p.y,p.z⟩ : PointAdd.Point Nat)) result.value
    unfold alternate
    rw [stack]
    have dest : entry.regs.get .rsi = s.regs.get .rsp + 96#64 := e.result
    rw [← dest]
    exact value

end Crypto.Secp256k1.PointMul.X86_64
