import Proofs.Ed25519Verify.RISCV64Equal
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.HMACSHA256 (BorrowedNative)

structure Invocation (base : Addr) where
  root : CPU
  machine : Machine
  board : ScalarBoard machine
  state : StateAgrees machine root
  scope : BorrowScope
  text : Region
  input : EntryInput base scope root text

def Invocation.publiclyAgrees {base} (a b : Invocation base) : Prop :=
  ∃ h : a.text = b.text, SamePublic a.input (h.symm ▸ b.input)

theorem same_public_refl {base scope s text} (a : EntryInput base scope s text) : SamePublic a a :=
  ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def stationary (scope : BorrowScope) : Environment scope :=
  ⟨⟨fun _ cpu => cpu.mem, fun _ _ _ _ => rfl⟩, fun _ _ => ⟨fun _ => False, fun _ => False,
    fun _ => False, fun _ => False⟩, fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h⟩⟩

/-- Serial execution observes the entire memory with writes restricted to the frame and flag. -/
def serialScope (root : CPU) : BorrowScope :=
  ⟨fun _ => True, fun p => (rootFrame root).Contains p ∨ (flagArea root).Contains p⟩

private theorem serialRead {scope root area} (r : ReadArea scope root area) :
    ReadArea (serialScope root) root area :=
  ⟨r.ram, fun _ _ => .inl trivial, r.read⟩

private def EntryInput.serialInput {base scope root text} (a : EntryInput base scope root text) :
    EntryInput base (serialScope root) root text := by
  let c := a.key.caller
  let d := a.key.decoder
  let k := a.key
  let l := a.linked
  have caller : CallerInput base (serialScope root) root text :=
    ⟨c.pc, c.aligned, c.stackAlign, c.space, c.frame, fun _ => Or.inl,
      c.stackRead, c.stackWrite, c.image, fun _ _ => .inl trivial, c.wrapper, c.codeApart⟩
  have decoder : DecoderImages (base + 0xe90#64) (serialScope root) root text :=
    ⟨d.linked, d.codeInside, d.codeRAM, fun _ _ => .inl trivial,
      fun o h => serialRead (d.literals o h), d.literalInside, d.exactLiterals⟩
  have key : KeyInput base (serialScope root) root text :=
    ⟨caller, decoder, serialRead k.key, k.keyAligned, k.keyStack, k.keyFlag, k.flagText,
      ⟨k.flag.ram, fun _ => Or.inr, k.flag.write⟩, k.flagStack⟩
  have linked : Linked base (serialScope root) root text :=
    ⟨l.hash, l.hashWrapper, l.hashSHA, serialRead l.count, l.countInside, l.countRead, l.countValue,
      l.reduce, l.reduceInside, serialRead l.pool, l.poolInside, l.poolWords,
      l.multiply, l.multiplyInside, serialRead l.generator, l.generatorInside, l.generatorBytes,
      l.subtract, l.subtractInside, l.subtractSuffix, l.add, l.addChild, serialRead l.coefficient,
      l.coefficientBytes, l.addInside, l.encode, l.encodeInside⟩
  exact ⟨key, linked, a.message, a.extent, serialRead a.descriptor, a.descriptorAligned,
    a.descriptorLayout, a.descriptorFit, a.descriptorValue, a.descriptorFrame, a.descriptorFlag,
    serialRead a.signature, a.signatureAligned, a.signatureFrame, a.signatureFlag, a.flagAligned, a.returnEven⟩

structure SerialOutcome (root out : CPU) (spec : Crypto.Reference.Ed25519VerifyRFC.Result) : Prop where
  returns : Returned root out spec.status.toBitVec
  flag : out.mem.read64 (root.reg 13#5) = match spec.valid with
    | none => root.mem.read64 (root.reg 13#5)
    | some v => if v then 1#64 else 0#64
  frame : ∀ p, ¬(rootFrame root).Contains p →
    (spec.valid = none ∨ ¬(flagArea root).Contains p) → out.mem.cells p = root.mem.cells p

private theorem EntryInput.serial_message {base scope root text} (a : EntryInput base scope root text) :
    a.serialInput.message = a.message := rfl

private theorem EntryInput.serial_spec {base scope root text} (a : EntryInput base scope root text) :
    specification a.serialInput = specification a := by
  unfold specification
  rw [a.serial_message]

attribute [local irreducible] EntryInput.serialInput specification callBound

theorem equal_serial {base scope s text} (a : EntryInput base scope s text)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ ev next out, Progress (serialScope s) (stationary (serialScope s)) 0 m s ev next out ∧
      SerialOutcome s out (specification a) ∧ ev.length ≤ callBound a.message.bytes.size := by
  let c : EntryInput base (serialScope s) s text := a.serialInput
  obtain ⟨ev, next, _, out, _, run, _, value, _, bound⟩ :=
    (equal c c (same_public_refl c) (stationary _) (stationary _) 0 0 m m board board state state).execution
  have spec : specification c = specification a := a.serial_spec
  have bytes : c.message.bytes.size = a.message.bytes.size := congrArg (fun b => b.bytes.size) a.serial_message
  rw [spec] at value
  rw [bytes] at bound
  exact ⟨ev,next,out,run,⟨value.returns,value.flag,fun p => value.frame p (.inl trivial)⟩,bound⟩

def execution {base} (a : Invocation base) (env : Environment a.scope)
    (events : List (List Access)) (out : CPU × Machine) : Prop :=
  Run env 0 a.machine a.root events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree a.machine out.2

private theorem Progress.execution {base} {a : Invocation base} {env ev out}
    (p : Progress a.scope env 0 a.machine a.root ev out.2 out.1) : execution a env ev out :=
  ⟨p.ran, p.state, p.system⟩

def verifyContract : BorrowedNative where
  State := CPU × Machine
  Event := List Access
  Call := Invocation
  Environment := fun a => Environment a.scope
  Profile := fun _ => Unit
  scope a := a.scope
  accesses := List.map memoryEvent
  environmentAccess env tick state := env.event tick state.1
  permittedEnvironment env tick state := env.permitted tick state.1
  result a out := Outcome a.scope a.root out.1 (specification a.input) ∧
    readGpr out.2 3 = readGpr a.machine 3 ∧ readGpr out.2 4 = readGpr a.machine 4
  stepBound a := callBound a.input.message.bytes.size
  scheduled := execution
  costed a env _ events out units := execution a env events out ∧
    units = events.length ∧ units ≤ callBound a.input.message.bytes.size
  samePublic := Invocation.publiclyAgrees

private theorem complete : verifyContract.Complete := by
  intro base a env
  obtain ⟨ev, next, _, out, _, run, _, value, _, bound⟩ :=
    (equal a.input a.input (same_public_refl a.input) env env 0 0 a.machine a.machine
      a.board a.board a.state a.state).execution
  have gp : readGpr next 3 = readGpr a.machine 3 :=
    (run.state.regs.gprs 3).trans ((congrArg some (value.returns.platform 3 (.inl rfl))).trans
      (a.state.regs.gprs 3).symm)
  have tp : readGpr next 4 = readGpr a.machine 4 :=
    (run.state.regs.gprs 4).trans ((congrArg some (value.returns.platform 4 (.inr rfl))).trans
      (a.state.regs.gprs 4).symm)
  refine ⟨(out,next), ev, run.execution, bound, ⟨value,gp,tp⟩, ?_⟩
  intro e found access member
  obtain ⟨op, ho, rfl⟩ := List.mem_map.mp member
  exact run.access e found op ho

private theorem timing : verifyContract.Timing := by
  intro base a b envL envR agree _
  obtain ⟨s, ml, bl, sl, sc, x, c⟩ := a
  obtain ⟨t, mr, br, sr, tc, y, d⟩ := b
  obtain ⟨hx, pub⟩ := agree
  change x = y at hx
  subst y
  obtain ⟨ev, nl, nr, u, v, runL, runR, _, _, bound⟩ :=
    (equal c d pub envL envR 0 0 ml mr bl br sl sr).execution
  have boundR : ev.length ≤ callBound d.message.bytes.size := pub.length ▸ bound
  exact ⟨(u,nl), (v,nr), ev, ev.length, ⟨runL.execution,rfl,bound⟩, ⟨runR.execution,rfl,boundR⟩⟩

namespace ed25519_verify

def requirements : Stateless.Requirements := verifyContract.requirements

theorem equal : Stateless.Equal requirements :=
  verifyContract.equal complete timing (fun _ => ()) (fun h => h.1)

end ed25519_verify
end Crypto.Ed25519.Verify.RISCV64
