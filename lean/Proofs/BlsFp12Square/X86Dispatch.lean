import Proofs.BlsFp12Square.X86WrapperFrame

namespace Crypto.BlsFp12Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (Replay fetch_loaded)
open Crypto.P256.ModAdd.X86_64 (DataGrants checkFragment fragment_replay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def wrapperShape (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

theorem wrapper_replay {s t : Cpu} {ops : List Instr} {events : List Event}
    {base : Val} {a : Authority} (h : Crypto.P256.ModAdd.X86_64.Replay x86Instructions base a s ops events t)
    (checked : ops.all wrapperShape = true) :
    Crypto.X86_64.FieldReplay.Replay decoder x86Instructions base a s ops events t := by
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

def siteBounds (sites : List (Site × Nat)) : Bool :=
  sites.all (fun (_, o) => decide (o + 5 < Crypto.Keccak256.byteLength x86Instructions))

theorem checked_bounds : siteBounds stages = true := by decide +kernel

private theorem arg_grants (a : Authority) (site : Site) (s : Cpu) :
    DataGrants a (arguments site) s := by
  rcases site with ⟨i, op⟩
  cases i <;> cases op <;> exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, by
    first | trivial | exact ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

structure Located (start curr : Cpu) (site : Site) : Prop where
  pc : curr.rip = (anchor start site.operation.callee).rip
  output : curr.regs.get .rdi = site.destination.address (layout start)
  first : curr.regs.get .rsi = (Operation.firstArg site.operation).address (layout start)
  second : ∀ b, Operation.secondArg site.operation = some b → curr.regs.get .rdx = b.address (layout start)
  stack : curr.regs.get .rsp = (layout start).scratch - 8#64
  returnCanonical : X86.canonical (curr.mem.readSize .q (curr.regs.get .rsp)) = true
  live : curr.ms = none

structure Dispatched (start before args child : Cpu) (site : Site) (offset : Nat)
    (a : Authority) (events : List Event) : Prop where
  trace : ∃ head, Replay decoder x86Instructions start.rip a before (arguments site) head args ∧
    events = head ++ [callEvent site offset args]
  path : Path start a before events child
  entry : Located start child site
  pointers : Pointers start args
  priorMem : args.mem = before.mem
  pushed : child.mem = before.mem.writeSize .q (child.regs.get .rsp) (resume offset start.rip)
  continuation : child.mem.readSize .q (child.regs.get .rsp) = resume offset start.rip
  beforeLive : before.ms = none

private theorem dest_text (s : Cpu) (site : Site) :
    ∃ image : Image, image.addr s = callee site s.rip ∧ 0 < Crypto.Keccak256.byteLength image.bytes := by
  rcases site with ⟨i, op⟩
  cases op
  · exact ⟨.multiply .wrapper, rfl, by decide +kernel⟩
  · exact ⟨.addition .wrapper, rfl, by decide +kernel⟩
  · exact ⟨.subtract .wrapper, rfl, by decide +kernel⟩
  · exact ⟨.rotation .wrapper, rfl, by decide +kernel⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 4500000 in
theorem dispatch {base : Val} (c : Invocation base) {curr : Cpu} {site : Site} {off pos : Nat}
    {rest : List (Site × Nat)} (loaded : Placed c.cpu curr c.authority)
    (ptr : Pointers c.cpu curr) (live : curr.ms = none)
    (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 pos)
    (fits : off + 5 < Crypto.Keccak256.byteLength x86Instructions)
    (cert : checkStages pos ((site, off) :: rest) = true) :
    ∃ events, Dispatched c.cpu curr (callArguments site curr) (callState site off c.cpu.rip (callArguments site curr))
      site off c.authority events := by
  let args := callArguments site curr
  let next := callState site off c.cpu.rip args
  have p := prepare site curr live
  have launchable := p.live.trans live
  have cert' := cert
  simp only [checkStages, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at cert'
  obtain ⟨⟨⟨argLen, argCode⟩, callCode⟩, _⟩ := cert'
  have atBranch : args.rip = c.cpu.rip + BitVec.ofNat 64 off := by
    rw [p.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, argLen]
  obtain ⟨head, common⟩ := fragment_replay argCode pc (loaded.image .wrapper)
    (loaded.exec .wrapper) (arg_grants _ _ _) launchable
  -- The checked wrapper fragment uses the modular decoder and only LEA instructions.
  have replay := wrapper_replay common (by
    rcases site with ⟨i, op⟩
    cases i <;> cases op <;> rfl)
  have prepPath : Path c.cpu c.authority curr head args := by
    simpa only [List.append_nil] using Path.localSegment replay (.nil _)
  have byteFit : off < 2^64 := by
    rw [show Crypto.Keccak256.byteLength x86Instructions = 245 by decide +kernel] at fits
    omega
  have wrapperMapped : Crypto.X86_64.FieldReplay.loaded x86Instructions c.cpu.rip args := by
    intro j hj
    change UInt8.ofBitVec (args.mem.read _) = _
    rw [p.memory]
    exact loaded.image .wrapper j hj
  have target : X86.canonical (callee site c.cpu.rip) = true := by
    obtain ⟨image, addr, inText⟩ := dest_text c.cpu site
    have check := ((loaded.exec image).code 0 inText).1
    simpa only [addr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using check
  have slot : args.regs.get .rsp - 8#64 = (slice (stack c.cpu) 1144 8).base := by
    rw [p.stack, ptr.work]
    change c.cpu.regs.get .rsp - 920#64 - 8#64 = c.cpu.regs.get .rsp - 2072#64 + 1144#64
    bv_omega
  have grants : PermittedAccesses c.authority args (call site off) (callEvent site off args).2.2 := by
    constructor
    · intro addr hit
      obtain ⟨j, inside, rfl⟩ := hit
      rw [atBranch, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply (loaded.exec .wrapper).code
      change off + j < Crypto.Keccak256.byteLength x86Instructions
      change j < 5 at inside
      omega
    · intro access h addr inside
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨i, size, rfl⟩ := inside
      rw [slot]
      apply c.writeStack
      exact slice_inside _ 1144 8 c.stackValid (by change 1144+8 ≤ 2072; decide) (by decide) _
        (caller_region_contains_offset _
          (slice_valid _ 1144 8 c.stackValid (by change 1144+8 ≤ 2072; decide) (by decide)) i size)
  have linkCanonical : X86.canonical (resume off c.cpu.rip) = true := ((loaded.exec .wrapper).code _ fits).1
  have link : next.mem.readSize .q (next.regs.get .rsp) = resume off c.cpu.rip := by
    unfold next callState
    rw [Regs.get_set_same, readSize_writeSize_q]
  have exitedSp : next.regs.get .rsp = (layout c.cpu).scratch - 8#64 := by
    unfold next callState
    rw [Regs.get_set_same, p.stack, ptr.work]
  have rest : Path c.cpu c.authority args [callEvent site off args] next :=
    .call site off launchable (fetch_loaded wrapperMapped atBranch byteFit callCode) atBranch target grants (.nil _)
  refine ⟨head ++ [callEvent site off args], ⟨head, replay, rfl⟩, prepPath.append rest,
    ⟨rfl, ?_, ?_, ?_, exitedSp, link.symm ▸ linkCanonical, launchable⟩,
    ⟨p.dst.trans ptr.output, p.left.trans ptr.input, p.stack.trans ptr.work⟩,
    p.memory, ?_, link, live⟩
  · change (args.regs.set .rsp _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), p.output]
    rcases site with ⟨dst, op⟩
    cases dst with
    | scratch j =>
      change curr.regs.get .rsp + _ = _
      rw [ptr.work]
      rfl
    | result j =>
      change curr.regs.get .rbx + BitVec.ofNat 64 (288 * j.val) = _
      rw [ptr.output]
      rfl
  · change (args.regs.set .rsp _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), p.first]
    exact ptr.address _
  · intro op h
    change (args.regs.set .rsp _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), p.second op h]
    exact ptr.address _
  · change args.mem.writeSize .q _ _ =
      curr.mem.writeSize .q ((args.regs.set .rsp (args.regs.get .rsp - 8#64)).get .rsp) _
    rw [p.memory, Regs.get_set_same]

end Crypto.BlsFp12Square.X86_64
