import Proofs.Poly1305.ARM64PolyCalls
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.ChaCha20.ARM64 (execute)

theorem Replay.decoded_events {image : Arm64.Program} {s out : Arm64.State} {ops : List Arm64.Instr}
    {seen : List InstructionObservation} (run : Replay image s ops seen out) :
    seen = decodedEvents ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => exact congrArg (List.cons _) ih

structure HelperAddresses (base : Word) (label : CallId) where
  sp : Word
  state : Word
  argument : Word
  count : Nat
  control : Word := 0#64

structure HelperBody (base : Word) (label : CallId) (addresses : HelperAddresses base label)
    (s : Arm64.State) : Prop where
  pc : s.pc = label.site.callee.address base
  sp : s.sp = addresses.sp
  state : s.readReg64 .x0 = addresses.state
  argument : s.readReg64 .x1 = addresses.argument
  count : label.site.callee = .absorb → blocksInputCount s = addresses.count
  control : label.site.callee = .absorb → s.readReg64 .x2 = addresses.control
  link : s.readReg64 .lr = label.resume base

def callEvent (base : Word) (label : CallId) (sp : Word) : InstructionObservation :=
  ⟨label.site.caller.address base + BitVec.ofNat 64 label.site.offset, label.site.callee.address base, sp, sp, []⟩

inductive HelperTrace (base : Word) (label : CallId) (addresses : HelperAddresses base label) :
    List InstructionObservation → Prop where
  | init {s t : Arm64.State} {body : List InstructionObservation}
      (kind : label.site.callee = .initialize)
      (origin : HelperBody base label addresses s)
      (native : Replay (initImage (LinkedRoutine.initialize.address base)) s initProgram body t) :
      HelperTrace base label addresses (callEvent base label addresses.sp :: body)
  | absorb {s t : Arm64.State} {body : List InstructionObservation}
      (kind : label.site.callee = .absorb)
      (origin : HelperBody base label addresses s)
      (native : Replay (blocksImage (LinkedRoutine.absorb.address base)) s (blocksPath addresses.count) body t) :
      HelperTrace base label addresses (callEvent base label addresses.sp :: body)
  | emit {s t : Arm64.State} {body : List InstructionObservation}
      (kind : label.site.callee = .emit)
      (origin : HelperBody base label addresses s)
      (native : Replay (emitImage (LinkedRoutine.emit.address base)) s emitProgram body t) :
      HelperTrace base label addresses (callEvent base label addresses.sp :: body)

private theorem helper_addresses {base : Word} {label : CallId} {args : HelperAddresses base label} {s t : Arm64.State}
    (a : HelperBody base label args s) (b : HelperBody base label args t) : SameHelperAddresses s t :=
  ⟨a.pc.trans b.pc.symm, a.sp.trans b.sp.symm, a.state.trans b.state.symm,
    a.argument.trans b.argument.symm, a.link.trans b.link.symm⟩

theorem HelperTrace.determined {base : Word} {label : CallId} {args : HelperAddresses base label}
    {x y : List InstructionObservation} (a : HelperTrace base label args x) (b : HelperTrace base label args y) :
    x = y := by
  cases a with
  | init kind first left =>
    cases b with
    | init _ second right =>
      rw [init_public_trace left right (helper_addresses first second)]
    | absorb incompatible _ _ => simp [kind] at incompatible
    | emit incompatible _ _ => simp [kind] at incompatible
  | absorb kind first left =>
    cases b with
    | absorb _ second right =>
      have state := helper_addresses first second
      have comparison := SameBlockPublic.entry (kind ▸ first.pc) (kind ▸ second.pc)
        state.sp state.state state.key ((first.control kind).trans (second.control kind).symm)
        (BitVec.eq_of_toNat_eq ((first.count kind).trans (second.count kind).symm)) state.link
      rw [blocks_public_trace left right comparison]
    | init incompatible _ _ => simp [kind] at incompatible
    | emit incompatible _ _ => simp [kind] at incompatible
  | emit kind first left =>
    cases b with
    | emit _ second right =>
      rw [emit_public_trace left right (helper_addresses first second)]
    | init incompatible _ _ => simp [kind] at incompatible
    | absorb incompatible _ _ => simp [kind] at incompatible

private theorem DecodedCallBody.call_event {base : Word} {label : CallId} {entry out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation} {args : HelperAddresses base label}
    (body : DecodedCallBody base label entry code out events) (site : CallReady base label entry)
    (sp : entry.sp = args.sp) :
    instructionObservation (.bl label.site.displacement) entry = callEvent base label args.sp := by
  change InstructionObservation.mk entry.pc (label.enter entry).pc entry.sp (label.enter entry).sp [] = _
  rw [site.pc, body.pc, label.stack, sp]
  rfl

theorem DecodedCallBody.init_trace {base : Word} {label : CallId} {s out : Arm64.State}
    {events : List InstructionObservation} {args : HelperAddresses base label}
    (body : DecodedCallBody base label s initProgram out events) (site : CallReady base label s)
    (kind : label.site.callee = .initialize) (sp : s.sp = args.sp)
    (state : s.readReg64 .x1 = args.argument) (key : s.readReg64 .x0 = args.state) :
    HelperTrace base label args events := by
  obtain ⟨inside, eq, replay⟩ := body.body
  rw [eq, body.call_event site sp]
  exact .init kind ⟨body.pc, (label.stack s).trans sp, (label.statePointer s).trans key,
    (label.secondArgument s).trans state, fun impossible => by simp [kind] at impossible,
    fun impossible => by simp [kind] at impossible, body.link⟩
    (by simpa only [kind] using replay)

theorem DecodedCallBody.blocks_trace {base : Word} {label : CallId} {s out : Arm64.State}
    {events : List InstructionObservation} {args : HelperAddresses base label}
    (body : DecodedCallBody base label s (blocksPath (blocksInputCount (label.enter s))) out events)
    (site : CallReady base label s) (kind : label.site.callee = .absorb) (sp : s.sp = args.sp)
    (state : s.readReg64 .x0 = args.state) (source : s.readReg64 .x1 = args.argument)
    (len : blocksInputCount (label.enter s) = args.count)
    (control : (label.enter s).readReg64 .x2 = args.control) : HelperTrace base label args events := by
  obtain ⟨inside, eq, replay⟩ := body.body
  rw [eq, body.call_event site sp]
  exact .absorb kind ⟨body.pc, (label.stack s).trans sp, (label.statePointer s).trans state,
    (label.secondArgument s).trans source, fun _ => len, fun _ => control, body.link⟩ (by simpa only [kind, len] using replay)

theorem DecodedCallBody.emit_trace {base : Word} {label : CallId} {s out : Arm64.State}
    {events : List InstructionObservation} {args : HelperAddresses base label}
    (body : DecodedCallBody base label s emitProgram out events) (site : CallReady base label s)
    (kind : label.site.callee = .emit) (sp : s.sp = args.sp)
    (state : s.readReg64 .x0 = args.state) (tag : s.readReg64 .x1 = args.argument) :
    HelperTrace base label args events := by
  obtain ⟨inside, eq, replay⟩ := body.body
  rw [eq, body.call_event site sp]
  exact .emit kind ⟨body.pc, (label.stack s).trans sp, (label.statePointer s).trans state,
    (label.secondArgument s).trans tag, fun impossible => by simp [kind] at impossible,
    fun impossible => by simp [kind] at impossible, body.link⟩
    (by simpa only [kind] using replay)

def nextEvent (pc sp : Word) (accesses : List DataAccess := []) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, accesses⟩

def emptyEvents (pc sp : Word) (n : Nat) : List InstructionObservation :=
  (List.range n).map fun i => nextEvent (pc + BitVec.ofNat 64 (4 * i)) sp

structure MacTraceInput where
  entry : Word
  stack : Word
  ret : Word
  key : Word
  message : Word
  tag : Word
  offset : Nat
  count : Nat
  deriving DecidableEq

def MacTraceInput.localSP (a : MacTraceInput) : Word := a.stack - 192#64
def MacTraceInput.payload (a : MacTraceInput) : Word := a.message + BitVec.ofNat 64 a.offset
def MacTraceInput.fullLength (a : MacTraceInput) : Nat := a.count / 16 * 16
def MacTraceInput.tailLength (a : MacTraceInput) : Nat := a.count % 16

def startEvents (a : MacTraceInput) : List InstructionObservation :=
  let s := a.stack - 96#64
  let pc := a.entry
  let sp := a.localSP
  frameEnterEvents pc a.stack 96#64 ++
    [⟨pc + 28#64, pc + 32#64, s, sp, []⟩,
     nextEvent (pc + 32#64) sp, nextEvent (pc + 36#64) sp [⟨false, a.message + 8#64, 8⟩],
     nextEvent (pc + 40#64) sp, nextEvent (pc + 44#64) sp [⟨false, a.message + 16#64, 8⟩],
     nextEvent (pc + 48#64) sp, nextEvent (pc + 52#64) sp, nextEvent (pc + 56#64) sp]

def guardEvents (a : MacTraceInput) : List InstructionObservation :=
  [nextEvent (a.entry + 96#64) a.localSP,
   ⟨a.entry + 100#64, a.entry + (if a.tailLength = 0 then 180#64 else 104#64), a.localSP, a.localSP, []⟩]

def copyIterationEvents (pc sp source target : Word) (n i : Nat) : List InstructionObservation :=
  [nextEvent pc sp [⟨false, source + BitVec.ofNat 64 i, 1⟩],
   nextEvent (pc + 4#64) sp [⟨true, target + BitVec.ofNat 64 i, 1⟩],
   nextEvent (pc + 8#64) sp, nextEvent (pc + 12#64) sp,
   ⟨pc + 16#64, if i + 1 < n then pc else pc + 20#64, sp, sp, []⟩]

def tailCopyEvents (pc sp source target : Word) (n count : Nat) : List InstructionObservation :=
  (List.range count).flatMap (copyIterationEvents pc sp source target n)

def tailSetupEvents (pc sp : Word) : List InstructionObservation :=
  [nextEvent pc sp [⟨true, sp + 64#64, 8⟩, ⟨true, sp + 64#64 + 8#64, 8⟩]] ++
    emptyEvents (pc + 4#64) sp 4

def tailMarkerEvents (pc sp buffer : Word) (n : Nat) : List InstructionObservation :=
  [nextEvent pc sp, nextEvent (pc + 4#64) sp [⟨true, buffer + BitVec.ofNat 64 n, 1⟩]] ++
    emptyEvents (pc + 8#64) sp 4 ++
      [nextEvent (pc + 24#64) sp [⟨true, sp + 80#64, 8⟩, ⟨true, sp + 80#64 + 8#64, 8⟩],
       nextEvent (pc + 28#64) sp]

def tailPreparationAt (pc sp source : Word) (n : Nat) : List InstructionObservation :=
  tailSetupEvents pc sp ++ tailCopyEvents (pc + 20#64) sp source (sp + 64#64) n n ++
    tailMarkerEvents (pc + 40#64) sp (sp + 64#64) n

def tailPreparationEvents (a : MacTraceInput) : List InstructionObservation :=
  tailPreparationAt (a.entry + 104#64) a.localSP (a.payload + BitVec.ofNat 64 a.fullLength) a.tailLength

def returnEvents (a : MacTraceInput) : List InstructionObservation :=
  let sp := a.stack - 96#64
  let pc := a.entry
  [nextEvent (pc + 192#64) a.localSP, ⟨pc + 196#64, pc + 200#64, a.localSP, sp, []⟩] ++
  frameReturnEvents (pc + 200#64) sp 96#64 a.ret

def initArgs (base : Word) (a : MacTraceInput) : HelperAddresses base .macInit :=
  ⟨a.localSP, a.key, a.localSP, 0, 0#64⟩

def fullArgs (base : Word) (a : MacTraceInput) : HelperAddresses base .macFull :=
  ⟨a.localSP, a.localSP, a.payload, a.fullLength, a.localSP + 80#64⟩

def tailArgs (base : Word) (a : MacTraceInput) : HelperAddresses base .macTail :=
  ⟨a.localSP, a.localSP, a.localSP + 64#64, 16, a.localSP + 80#64⟩

def emitArgs (base : Word) (a : MacTraceInput) : HelperAddresses base .macEmit :=
  ⟨a.localSP, a.localSP, a.tag, 0, 0#64⟩

def MacTailTrace (base : Word) (a : MacTraceInput) (events : List InstructionObservation) : Prop :=
  if a.tailLength = 0 then events = []
  else ∃ rec, HelperTrace base .macTail (tailArgs base a) rec ∧ events = tailPreparationEvents a ++ rec

theorem MacTailTrace.determined {base : Word} {a : MacTraceInput} {x y : List InstructionObservation}
    (left : MacTailTrace base a x) (right : MacTailTrace base a y) : x = y := by
  unfold MacTailTrace at left right
  by_cases empty : a.tailLength = 0
  · rw [if_pos empty] at left right
    exact left.trans right.symm
  · rw [if_neg empty] at left right
    obtain ⟨p, nativeA, rfl⟩ := left
    obtain ⟨q, nativeB, rfl⟩ := right
    rw [nativeA.determined nativeB]

def fullPreparationEvents (pc sp : Word) : List InstructionObservation :=
  emptyEvents pc sp 5 ++
    [nextEvent (pc + 20#64) sp [⟨true, sp + 80#64, 8⟩, ⟨true, sp + 80#64 + 8#64, 8⟩],
     nextEvent (pc + 24#64) sp]

structure MacTrace (base : Word) (a : MacTraceInput) (events : List InstructionObservation) : Prop where
  pieces : ∃ init full tail emit,
    HelperTrace base .macInit (initArgs base a) init ∧ HelperTrace base .macFull (fullArgs base a) full ∧
    MacTailTrace base a tail ∧ HelperTrace base .macEmit (emitArgs base a) emit ∧
    events = startEvents a ++ init ++ fullPreparationEvents (a.entry + 64#64) a.localSP ++ full ++ guardEvents a ++ tail ++
      emptyEvents (a.entry + 180#64) a.localSP 2 ++ emit ++ returnEvents a

theorem MacTrace.determined {base : Word} {a : MacTraceInput} {x y : List InstructionObservation}
    (left : MacTrace base a x) (right : MacTrace base a y) : x = y := by
  obtain ⟨i, f, t, e, ir, fr, tr, er, rfl⟩ := left.pieces
  obtain ⟨i', f', t', e', ir', fr', tr', er', rfl⟩ := right.pieces
  rw [ir.determined ir', fr.determined fr', tr.determined tr', er.determined er']

end Crypto.Poly1305.ARM64
