import Proofs.Ed25519PointAdd.X86FieldCalls
import Proofs.Ed25519PointEncode.X86SerialChildren

namespace Crypto.Ed25519.PointAdd.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess ObservedByte savedReg)
open Crypto.X25519.Add (fieldRegion)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Poly1305.X86_64 (Replay ScheduledExecution)
open Crypto.Ed25519.PointEncode.X86_64 (idle)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def childOps : Operation → List Instr
  | .multiply => Crypto.Ed25519.FeMul.X86_64.program
  | .add => Crypto.Ed25519.Add.X86_64.program
  | .sub => Crypto.Ed25519.Sub.X86_64.program

def ChildReplay (op : Operation) (base : Val) (auth : Authority) (s : Cpu)
    (events : List Event) (out : Cpu) : Prop :=
  match op with
  | .multiply => Replay (childBytes .multiply) (childBase base .multiply) auth s
      (childOps .multiply) events out
  | .add => Crypto.Ed25519.Add.X86_64.Replay (childBytes .add) (childBase base .add) auth s
      (childOps .add) events out
  | .sub => Crypto.X25519.Add.X86_64.Replay (childBytes .sub) (childBase base .sub) auth s
      (childOps .sub) events out

def values (base : Val) (s : Cpu) : Values := fun slot => (memoryWords s (slotAddress base s slot)).bytes

def childBound : Operation → Nat
  | .multiply => 157
  | .add | .sub => 23

structure ChildTrace {base : Val} (c : Invocation base) (s out : Cpu) (i : Cursor) where
  events : List Event
  replay : ChildReplay (stage i).operation base c.auth (called i s) events out
  path : NativePath base c.auth (called i s) events out
  bound : events.length ≤ childBound (stage i).operation
  status : out.regs.get .rax = 0
  live : out.ms = none
  pc : out.rip = base + BitVec.ofNat 64 (callSite i + 5)
  stack : out.regs.get .rsp = s.regs.get .rsp
  destination : out.regs.get .rbx = s.regs.get .rbx
  outside : ∀ p, ¬(fieldRegion (slotAddress base s (stage i).dst)).Contains p →
    ¬(nestedScratch s).Contains p → ¬(nestedLink s).Contains p → out.mem.read p = s.mem.read p
  field : (stage i).Relation (values base s (stage i).left) (values base s (stage i).right) (values base out (stage i).dst)

theorem idleReplay {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Val} {auth : Authority}
    {tick : Nat} {s t out : Cpu} {ops : List Instr} {events : List Event}
    (replay : Replay bytes base auth s ops events t)
    (schedule : ScheduledExecution bytes base auth (idle scope) tick s events out) : t = out := by
  induction replay generalizing tick with
  | nil => cases schedule; rfl
  | step _ _ _ _ _ _ ih =>
    cases schedule with
    | step _ _ _ _ _ later => exact ih later

theorem subIdleReplay {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Val} {auth : Authority}
    {tick : Nat} {s t out : Cpu} {ops : List Instr} {events : List Event}
    (replay : Crypto.X25519.Add.X86_64.Replay bytes base auth s ops events t)
    (schedule : Crypto.X25519.Add.X86_64.ScheduledExecution bytes base auth (idle scope) tick s events out) : t = out := by
  induction replay generalizing tick with
  | nil => cases schedule; rfl
  | step _ _ _ _ _ _ ih =>
    cases schedule with
    | step _ _ _ _ _ later => exact ih later

theorem addIdleReplay {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Val} {auth : Authority}
    {tick : Nat} {s t out : Cpu} {ops : List Instr} {events : List Event}
    (replay : Crypto.Ed25519.Add.X86_64.Replay bytes base auth s ops events t)
    (schedule : Crypto.Ed25519.Add.X86_64.ScheduledExecution bytes base auth (idle scope) tick s events out) : t = out := by
  induction replay generalizing tick with
  | nil => cases schedule; rfl
  | step _ _ _ _ _ _ ih =>
    cases schedule with
    | step _ _ _ _ _ later => exact ih later

theorem slotStable {base : Val} {s out : Cpu} (stack : out.regs.get .rsp = s.regs.get .rsp)
    (destination : out.regs.get .rbx = s.regs.get .rbx) (slot : Slot) :
    slotAddress base out slot = slotAddress base s slot := by
  cases slot <;> simp only [slotAddress, stack, destination]

theorem memoryWordsAgrees (s t : Cpu) (base : Val) (fit : (fieldRegion base).Valid)
    (held : ∀ p, (fieldRegion base).Contains p → s.mem.read p = t.mem.read p) :
    memoryWords s base = memoryWords t base := by
  have word (i : Fin 4) :
      s.mem.readSize .q (base + BitVec.ofNat 64 (8 * i.val)) =
      t.mem.readSize .q (base + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset _ fit (8 * i.val+j)
      (by change 8 * i.val+j < 32; have := i.isLt; omega)
    exact held _ inside
  unfold memoryWords
  have w0 := word 0
  simpa using congrArg₂
    (fun lo tail => Crypto.X25519.Add.Words.mk lo tail.1 tail.2.1 tail.2.2) w0
    (congrArg₂ Prod.mk (word 1) (congrArg₂ Prod.mk (word 2) (word 3)))

theorem StageBoundary.savedSlot {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (fit : slot.Valid) :
    memoryWords (called i s) (slotAddress base s slot) = memoryWords s (slotAddress base s slot) :=
  memoryWordsAgrees _ _ _ (h.slotExtent fit) (fun p seen => h.callKeeps p (fun touched =>
    h.linkSlot fit p ⟨touched, seen⟩))

theorem ChildTrace.keepsValue {base : Val} {c : Invocation base} {s out : Cpu} {i : Cursor}
    (trace : ChildTrace c s out i) (h : StageBoundary c s i) (slot : Slot) (valid : slot.Valid)
    (distinct : slot ≠ (stage i).dst) : values base out slot = values base s slot := by
  unfold values
  rw [slotStable trace.stack trace.destination]
  apply congrArg Crypto.X25519.Add.Words.bytes
  exact memoryWordsAgrees _ _ _ (h.slotExtent valid) (fun p touched => trace.outside p
    (fun dst => h.slotDisjoint (stage_slots i).2.2.1 valid (Ne.symm distinct) p ⟨dst, touched⟩)
    (fun scr => h.scratchSlot valid p ⟨scr, touched⟩)
    (fun link => h.linkSlot valid p ⟨link, touched⟩))

theorem serialMul {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .multiply) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := mulCall h op
  obtain ⟨out, events, native, schedule, count, result, owned⟩ :=
    Crypto.Ed25519.FeMul.X86_64.Standard.scheduledMul child (idle _)
  have checked := (idleReplay native schedule) ▸ native
  have checked' : Replay (childBytes .multiply) (childBase base .multiply) c.auth (called i s)
      (childOps .multiply) events out := checked
  let linked := NativePath.ofChild .multiply checked'
  have r := h.callEffect
  have stack : out.regs.get .rsp = s.regs.get .rsp := by
    change _ = s.regs.get .rsp
    rw [result.stack]
    change (called i s).regs.get .rsp + 8#64 = _
    rw [r.stack]
    bv_omega
  have dst := (result.regs ⟨0, by decide⟩).trans r.output
  refine ⟨out, ⟨⟨events, ?_, ?_, ?_, result.status, result.live, result.returns.trans r.returnWord,
    stack, dst, ?_, ?_⟩⟩⟩
  · rw [op]
    exact checked'
  · exact linked
  · rw [op]
    exact count
  · intro p noResult noScratch noLink
    refine (linked.keeps p (fun e present write => ?_)).trans (h.callKeeps p noLink)
    have exclusive := (owned e present).2.1 p write
    rcases exclusive with outHit | scratchHit
    · apply noResult
      change (fieldRegion ((called i s).regs.get .rdx)).Contains p at outHit
      rwa [r.destination] at outHit
    · apply noScratch
      change (⟨(called i s).regs.get .rsp - 72#64, 72⟩ : Region).Contains p at scratchHit
      rw [r.stack, BitVec.sub_sub, show 8#64 + 72#64 = 80#64 by decide] at scratchHit
      exact scratchHit
  · unfold Stage.Relation
    rw [op]
    change Crypto.X25519.Mul.RepresentsProduct
      (memoryWords s (slotAddress base s (stage i).left)).bytes
      (memoryWords s (slotAddress base s (stage i).right)).bytes
      (memoryWords out (slotAddress base out (stage i).dst)).bytes
    have residue := result.rfcResidue
    change EthLib.Base.ByteOrder.ofLE (memoryWords out ((called i s).regs.get .rdx)).bytes %
      Crypto.Ed25519.FeMul.rfcPrime =
      Crypto.Ed25519.FeMul.rfcProduct
        (memoryWords (called i s) ((called i s).regs.get .rdi)).bytes
        (memoryWords (called i s) ((called i s).regs.get .rsi)).bytes at residue
    rw [r.destination, r.left, r.right, h.savedSlot (stage_slots i).1, h.savedSlot (stage_slots i).2.1] at residue
    rw [slotStable stack dst]
    exact residue

theorem serialAdd {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .add) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := addCall h op
  obtain ⟨out, events, native, schedule, count, result, owned⟩ :=
    Crypto.Ed25519.Add.X86_64.Standard.scheduledAdd child (idle _)
  have checked := (addIdleReplay native schedule) ▸ native
  have checked' : ChildReplay .add base c.auth (called i s) events out := checked
  let linked := NativePath.ofAdd checked'
  have r := h.callEffect
  have stack : out.regs.get .rsp = s.regs.get .rsp := by
    change _ = s.regs.get .rsp
    rw [result.stack]
    change (called i s).regs.get .rsp + 8#64 = _
    rw [r.stack]
    bv_omega
  have dst := (result.regs ⟨0, by decide⟩).trans r.output
  refine ⟨out, ⟨⟨events, ?_, ?_, ?_, result.status, result.live, result.returns.trans r.returnWord,
    stack, dst, ?_, ?_⟩⟩⟩
  · rw [op]
    exact checked'
  · exact linked
  · rw [op]
    exact count
  · intro p noResult noScratch noLink
    refine (linked.keeps p (fun e present write => ?_)).trans (h.callKeeps p noLink)
    have exclusive := (owned e present).2.1 p write
    apply noResult
    change (fieldRegion ((called i s).regs.get .rdx)).Contains p at exclusive
    rwa [r.destination] at exclusive
  · unfold Stage.Relation
    rw [op]
    change Crypto.X25519.Add.RepresentsSum
      (memoryWords s (slotAddress base s (stage i).left)).bytes
      (memoryWords s (slotAddress base s (stage i).right)).bytes
      (memoryWords out (slotAddress base out (stage i).dst)).bytes
    have residue := result.fieldValue
    change EthLib.Base.ByteOrder.ofLE (memoryWords out ((called i s).regs.get .rdx)).bytes %
      Crypto.Ed25519.Add.rfcPrime =
      Crypto.Ed25519.Add.rfcSum
        (memoryWords (called i s) ((called i s).regs.get .rdi)).bytes
        (memoryWords (called i s) ((called i s).regs.get .rsi)).bytes at residue
    rw [r.destination, r.left, r.right, h.savedSlot (stage_slots i).1, h.savedSlot (stage_slots i).2.1] at residue
    rw [slotStable stack dst]
    exact residue

theorem serialSub {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .sub) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := subCall h op
  obtain ⟨out, events, native, schedule, count, result, owned⟩ :=
    Crypto.Ed25519.Sub.X86_64.Standard.scheduledSub child (idle _)
  have checked := (subIdleReplay native schedule) ▸ native
  have checked' : ChildReplay .sub base c.auth (called i s) events out := checked
  let linked := NativePath.ofSub checked'
  have r := h.callEffect
  have stack : out.regs.get .rsp = s.regs.get .rsp := by
    change _ = s.regs.get .rsp
    rw [result.stack]
    change (called i s).regs.get .rsp + 8#64 = _
    rw [r.stack]
    bv_omega
  have dst := (result.regs ⟨0, by decide⟩).trans r.output
  refine ⟨out, ⟨⟨events, ?_, ?_, ?_, result.status, result.live, result.returns.trans r.returnWord,
    stack, dst, ?_, ?_⟩⟩⟩
  · rw [op]
    exact checked'
  · exact linked
  · rw [op]
    exact count
  · intro p noResult noScratch noLink
    refine (linked.keeps p (fun e present write => ?_)).trans (h.callKeeps p noLink)
    have exclusive := (owned e present).2.1 p write
    apply noResult
    change (fieldRegion ((called i s).regs.get .rdx)).Contains p at exclusive
    rwa [r.destination] at exclusive
  · unfold Stage.Relation
    rw [op]
    change Crypto.Reference.Curve25519Sub.RepresentsDifference
      (memoryWords s (slotAddress base s (stage i).left)).bytes
      (memoryWords s (slotAddress base s (stage i).right)).bytes
      (memoryWords out (slotAddress base out (stage i).dst)).bytes
    have residue := result.fieldValue
    change EthLib.Base.ByteOrder.ofLE (memoryWords out ((called i s).regs.get .rdx)).bytes %
      Crypto.Ed25519.Sub.rfcPrime =
      Crypto.Ed25519.Sub.rfcDifference
        (memoryWords (called i s) ((called i s).regs.get .rdi)).bytes
        (memoryWords (called i s) ((called i s).regs.get .rsi)).bytes at residue
    rw [r.destination, r.left, r.right, h.savedSlot (stage_slots i).1, h.savedSlot (stage_slots i).2.1] at residue
    rw [slotStable stack dst]
    exact residue

end Crypto.Ed25519.PointAdd.X86_64
