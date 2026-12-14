import Proofs.BlsFp12MulLineStandard.X86Arguments
import Proofs.BlsFp12MulLineStandard.X86Schedule
import Proofs.BlsFp6Mul.X86Dispatch

namespace Crypto.BlsFp12MulLineStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay fetch_loaded loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants fragment_replay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private theorem pure_access (off : Nat) (reg : GPR) (op : Operand) (s : Cpu) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s (address off reg op) = some [] := by
  simp only [address]
  rfl

private theorem arg_grants (a : Authority) (site : Site) (off : Nat) (s : Cpu) :
    DataGrants a (arguments site off) s := by
  rcases site with ⟨i, op⟩
  cases op <;>
    refine ⟨⟨[], pure_access _ _ _ _, by simp⟩, ⟨⟨[], pure_access _ _ _ _, by simp⟩, ?_⟩⟩
  all_goals first | trivial | exact ⟨⟨[], pure_access _ _ _ _, by simp⟩, trivial⟩

def wrapperShape (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

theorem wrapper_replay {s t : Cpu} {ops : List Instr} {events : List Event}
    {base : Val} {a : Authority} (h : Crypto.P256.ModAdd.X86_64.Replay selectedInstructions base a s ops events t)
    (checked : ops.all wrapperShape = true) :
    Crypto.X86_64.FieldReplay.Replay decoder selectedInstructions base a s ops events t := by
  induction h with
  | nil => exact .nil _
  | @step s t i tail events data live fetch form observe grants _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have access : Crypto.BlsFpNeg.X86_64.localAccesses s i =
        Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
      rcases i with ⟨op, len⟩
      cases op <;> simp [wrapperShape] at checked
      all_goals rfl
    have localForm : Crypto.BlsFpNeg.X86_64.LocalForm i := by
      cases form with
      | scalar scalar => exact .scalar scalar
      | select _ _ _ _ _ same => simp [same, wrapperShape] at checked
      | selectRegister _ _ _ _ same => simp [same, wrapperShape] at checked
    exact .step live fetch localForm (access.trans observe) grants (ih checked.2)

private theorem address_form (off : Nat) (reg : GPR) (op : Operand) :
    wrapperShape (address off reg op) = true := by
  simp only [address]
  rfl

theorem args_form (site : Site) (off : Nat) :
    (arguments site off).all wrapperShape = true := by
  simp only [arguments, List.all_map]
  apply List.all_eq_true.mpr
  intro pair _
  exact address_form _ _ _

def entered (origin curr : Cpu) (site : Site) (off : Nat) : Cpu :=
  callState site off origin.rip (execute (arguments site off) curr)

structure Entered (origin child : Cpu) (site : Site) (off : Nat) : Prop where
  pc : child.rip = callee site origin.rip
  sp : child.regs.get .rsp = (layout origin).workBase - 8#64
  continuation : child.mem.readSize .q (child.regs.get .rsp) = resume off origin.rip
  live : child.ms = none
  input : child.regs.get .rbp = (layout origin).inputBase 0
  other : child.regs.get .r12 = (layout origin).inputBase 1
  line : child.regs.get .r13 = (layout origin).inputBase 2
  output : child.regs.get .rbx = (layout origin).resultBase
  arg0 : ∀ op, site.arguments[0]? = some op → child.regs.get .rdi = op.address (layout origin)
  arg1 : ∀ op, site.arguments[1]? = some op → child.regs.get .rsi = op.address (layout origin)
  arg2 : ∀ op, site.arguments[2]? = some op → child.regs.get .rdx = op.address (layout origin)

structure Dispatch {base : Val} (c : Invocation base) (curr : Cpu) (site : Site) (off : Nat)
    (events : List Event) : Prop where
  path : Path c.cpu c.authority curr events (entered c.cpu curr site off)
  child : Entered c.cpu (entered c.cpu curr site off) site off
  memory : (entered c.cpu curr site off).mem =
    curr.mem.writeSize .q ((entered c.cpu curr site off).regs.get .rsp) (resume off c.cpu.rip)
  trace : ∃ args, Replay decoder selectedInstructions c.cpu.rip c.authority curr (arguments site off) args
      (execute (arguments site off) curr) ∧
    events = args ++ [callEvent site off (execute (arguments site off) curr)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem dispatch {base : Val} (c : Invocation base) {curr : Cpu} {site : Site} {off start : Nat}
    {rest : List (Site × Nat)} (ptr : Pointers c.cpu curr) (live : curr.ms = none)
    (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 start) (member : (site, off) ∈ stages)
    (mapped : loaded selectedInstructions c.cpu.rip curr)
    (fits : off + 5 ≤ byteLength selectedInstructions)
    (checked : checkStages start ((site, off) :: rest) = true) :
    ∃ events, Dispatch c curr site off events := by
  let args := execute (arguments site off) curr
  let child := entered c.cpu curr site off
  have ready := prepared site off curr live
  have argsLive := ready.live.trans live
  simp only [checkStages, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨lengthCode, argCode⟩, callCode⟩, _⟩ := checked
  have branch : args.rip = c.cpu.rip + BitVec.ofNat 64 off := by
    rw [ready.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun i : Nat => c.cpu.rip + BitVec.ofNat 64 i) lengthCode
  obtain ⟨head, localReplay⟩ := fragment_replay argCode pc mapped (c.codeRights .wrapper)
    (arg_grants _ _ _ _) argsLive
  have replay : Replay decoder selectedInstructions c.cpu.rip c.authority curr
      (arguments site off) head args :=
    wrapper_replay localReplay (args_form site off)
  have mappedArgs : loaded selectedInstructions c.cpu.rip args := by
    intro i h
    change UInt8.ofBitVec (args.mem.read _) = _
    rw [ready.memory]
    exact mapped i h
  have limited : off < 2^64 := by
    rw [show byteLength selectedInstructions = 987 from by
      cases ‹FeatureProfile› with
      | mk fast => cases fast <;> decide +kernel] at fits
    omega
  have target : canonical (callee site c.cpu.rip) = true := by
    rw [c.pc]
    exact c.canonicalTarget (site, off) member
  have slot : args.regs.get .rsp - 8#64 = (regionSlice (frame c.cpu) 1160 8).base := by
    rw [ready.stack, ptr.work]
    change c.cpu.regs.get .rsp - 536#64 - 8#64 = c.cpu.regs.get .rsp - 1704#64 + 1160#64
    bv_omega
  have grants : PermittedAccesses c.authority args (call site off) (callEvent site off args).2.2 := by
    constructor
    · intro addr hit
      obtain ⟨j, inside, rfl⟩ := hit
      rw [branch, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply (c.codeRights .wrapper).code
      change off + j < byteLength selectedInstructions
      change j < 5 at inside
      omega
    · intro access h addr touched
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨i, size, rfl⟩ := touched
      rw [slot]
      apply c.writeStack
      exact regionSlice_inside _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1704; decide) _
        (caller_region_contains_offset _ (regionSlice_valid _ _ _ (frame_valid c)
          (by change 1160 + 8 ≤ 1704; decide)) i size)
  have link : child.mem.readSize .q (child.regs.get .rsp) = resume off c.cpu.rip := by
    unfold child entered callState
    rw [Regs.get_set_same, readSize_writeSize_q]
  have childSP : child.regs.get .rsp = (layout c.cpu).workBase - 8#64 := by
    unfold child entered callState
    rw [Regs.get_set_same, ready.stack, ptr.work]
  have first : Path c.cpu c.authority curr head args := by
    simpa only [List.append_nil] using Path.localSegment replay (.nil _)
  have last : Path c.cpu c.authority args [callEvent site off args] child :=
    .call site off argsLive (fetch_loaded mappedArgs branch limited callCode) branch target grants (.nil _)
  have kept (r : GPR) (apart : r ≠ .rsp) : child.regs.get r = args.regs.get r := by
    unfold child entered callState
    exact Regs.get_set_ne _ _ _ _ (Ne.symm apart)
  refine ⟨head ++ [callEvent site off args], first.append last,
    ⟨rfl, childSP, link, argsLive, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨head, replay, rfl⟩⟩
  · exact (kept .rbp (by decide)).trans (ready.input.trans ptr.input)
  · exact (kept .r12 (by decide)).trans (ready.other.trans ptr.other)
  · exact (kept .r13 (by decide)).trans (ready.line.trans ptr.line)
  · exact (kept .rbx (by decide)).trans (ready.output.trans ptr.output)
  · intro a h
    exact (kept .rdi (by decide)).trans ((ready.arg0 a h).trans (ptr.address a))
  · intro a h
    exact (kept .rsi (by decide)).trans ((ready.arg1 a h).trans (ptr.address a))
  · intro a h
    exact (kept .rdx (by decide)).trans ((ready.arg2 a h).trans (ptr.address a))
  · unfold entered callState
    rw [Regs.get_set_same, ready.memory]

end Crypto.BlsFp12MulLineStandard.X86_64
