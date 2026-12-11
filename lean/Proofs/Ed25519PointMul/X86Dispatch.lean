import Proofs.Ed25519PointMul.X86Scope

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess blockObservation SeedCallPlacement MachineSeedCallView machineSeedCall_replays)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants checkedFragment fragmentPlacement_fromText)
open Crypto.Poly1305.X86_64 (move move_effect callerStack)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)

inductive Child where
  | double
  | add

def Child.args : Child → List Instr
  | .double => mulDoubleArgs
  | .add => mulAddArgs

def Child.begin : Child → Nat
  | .double => 363
  | .add => 379

def Child.site : Child → Nat
  | .double => 374
  | .add => 398

def Child.offset : Child → Nat
  | .double => doubleOffset
  | .add => addOffset

def Child.displacement (ch : Child) : Val :=
  BitVec.ofNat 64 ch.offset - BitVec.ofNat 64 (ch.site + 5)

def Child.target (ch : Child) (base : Val) : Val := base + BitVec.ofNat 64 ch.offset

def Child.continuation (ch : Child) (base : Val) : Val := base + BitVec.ofNat 64 (ch.site + 5)

def argsRegisters (ch : Child) (s : Cpu) : Regs :=
  match ch with
  | .double => (s.regs.set .rdi (s.regs.get .rsp)).set .rsi (s.regs.get .rsp + 128#64)
  | .add => ((s.regs.set .rdi (s.regs.get .rsp + 128#64)).set
    .rsi (s.regs.get .rsp + 256#64)).set .rdx (s.regs.get .rsp)

theorem argsEffect (ch : Child) (s : Cpu) (live : s.ms = none) :
    run ch.args s = {s with
      regs := argsRegisters ch s
      rip := s.rip + BitVec.ofNat 64 (ch.site - ch.begin)} := by
  cases ch with
  | double =>
    let t := step (move .rdi .rsp) s
    have head := move_effect s .rdi .rsp live
    have tLive : t.ms = none := (congrArg Cpu.ms head).trans live
    change step ⟨.lea .q .rsi {base := some .rsp, disp := 128#64}, 8⟩ t = _
    rw [step_lea .q .rsi _ tLive rfl, show t = _ from head]
    simp [argsRegisters, Child.site, Child.begin, Ea.offset, Value.writeView_q, Regs.get_set_ne, BitVec.add_assoc]
  | add =>
    let a : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 128#64}, 8⟩
    let b : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 256#64}, 8⟩
    let t := step a s
    let u := step b t
    have first : t = {s with regs := s.regs.set .rdi (s.regs.get .rsp + 128#64), rip := s.rip + 8#64} := by
      change step ⟨.lea .q .rdi {base := some .rsp, disp := 128#64}, 8⟩ s = _
      rw [step_lea .q .rdi _ live rfl]
      simp [Ea.offset, Value.writeView_q]
    have tLive : t.ms = none := (congrArg Cpu.ms first).trans live
    have second : u = {t with regs := t.regs.set .rsi (t.regs.get .rsp + 256#64), rip := t.rip + 8#64} := by
      change step ⟨.lea .q .rsi {base := some .rsp, disp := 256#64}, 8⟩ t = _
      rw [step_lea .q .rsi _ tLive rfl]
      simp [Ea.offset, Value.writeView_q]
    have uLive : u.ms = none := (congrArg Cpu.ms second).trans tLive
    change step (move .rdx .rsp) u = _
    rw [move_effect u .rdx .rsp uLive, second, first]
    simp [argsRegisters, Child.site, Child.begin, Regs.get_set_ne, BitVec.add_assoc]

private theorem argsStack (ch : Child) (s : Cpu) :
    (argsRegisters ch s).get .rsp = s.regs.get .rsp := by
  cases ch <;> simp [argsRegisters, Regs.get_set_ne]

private theorem argsGrants (ch : Child) (s : Cpu) (auth : Authority) :
    observedDataGrants auth ch.args s := by
  cases ch
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

structure Dispatch (base : Val) (ch : Child) (auth : Authority) (s out : Cpu) (events : List Event) : Prop where
  path : NativePath base auth s events out
  count : events.length = ch.args.length + 1
  observed : events = blockObservation ch.args s ++
    [(base + BitVec.ofNat 64 ch.site, seedCall ch.displacement, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
  entry : out.rip = ch.target base
  returnWord : out.mem.readSize .q (out.regs.get .rsp) = ch.continuation base
  regs : out.regs = (argsRegisters ch s).set .rsp (s.regs.get .rsp - 8#64)
  live : out.ms = none
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (ch.continuation base)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem dispatch {base : Val} (c : Call base) (ch : Child) (s : Cpu)
    (text : TextLoaded base s) (origin : s.rip = base + BitVec.ofNat 64 ch.begin) (live : s.ms = none)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64) :
    ∃ out events, Dispatch base ch c.borrowed s out events := by
  let ready := run ch.args s
  have effect := argsEffect ch s live
  have awake : ready.ms = none := (congrArg Cpu.ms effect).trans live
  have placed := fragmentPlacement_fromText
    (decoder := pointDecode) (image := pointMulImage)
    (show checkedFragment pointDecode pointMulImage ch.begin ch.args = true by cases ch <;> decide +kernel)
    origin text.wrapper c.wrapperCode (argsGrants ch s c.borrowed) awake
  obtain ⟨head, path, count, observed⟩ := NativePath.ofSeedAccess placed
  have readyPC : ready.rip = base + BitVec.ofNat 64 ch.site := by
    rw [show ready.rip = s.rip + BitVec.ofNat 64 (ch.site - ch.begin) from congrArg Cpu.rip effect, origin, BitVec.add_assoc]
    cases ch <;> rfl
  have readySP : ready.regs.get .rsp = s.regs.get .rsp := (congrArg (fun x : Cpu => x.regs.get .rsp) effect).trans (argsStack ch s)
  have jump : ready.rip + 5#64 + ch.displacement = ch.target base := by
    rw [readyPC, BitVec.add_assoc, BitVec.add_assoc]
    cases ch <;> rfl
  have targetCanonical : canonical (ch.target base) = true := by
    apply c.addresses
    apply Or.inl
    apply Or.inl
    cases ch
    · exact .inr (.inr (.inl ⟨0, by decide +kernel, by simp [Child.target, Child.offset]⟩))
    · exact .inr (.inl ⟨0, by decide +kernel, by simp [Child.target, Child.offset]⟩)
  have extent : ch.site + 5 ≤ byteLength pointMulImage := by cases ch <;> decide +kernel
  have call : SeedCallPlacement pointMulImage base c.borrowed ready ch.site ch.displacement := by
    refine ⟨readyPC, (c.keepsText path text).wrapper, awake, ⟨?_, ?_⟩, jump.symm ▸ targetCanonical⟩
    · rintro p ⟨j, fit, rfl⟩
      change j < 5 at fit
      rw [readyPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.wrapperCode.code _ (by omega)
    · intro event member p region
      rw [seedCallAccess, List.mem_singleton] at member
      subst event
      obtain ⟨j, fit, rfl⟩ := region
      change j < 8 at fit
      rw [readySP, stack]
      have eq : c.cpu.regs.get .rsp - 440#64 - 8#64 + BitVec.ofNat 64 j =
          (stackRegion c.cpu).base + BitVec.ofNat 64 (712 + j) := by
        unfold stackRegion
        simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
        bv_omega
      rw [eq]
      have h := c.stackOffset (712+j) (by omega)
      exact ⟨c.addresses _ (.inr (.inl h)), c.stackWrite _ h, .inl h⟩
  have native := machineSeedCall_replays pointDecode pointMulImage base c.borrowed ready ch.site ch.displacement
    (by cases ch <;> decide) (by cases ch <;> decide +kernel) call
  have link : ready.rip + 5#64 = ch.continuation base := by
    rw [readyPC, BitVec.add_assoc]
    cases ch <;> rfl
  have regs : (step (seedCall ch.displacement) ready).regs =
      (argsRegisters ch s).set .rsp (s.regs.get .rsp - 8#64) := by
    unfold seedCall
    rw [direct_call _ _ awake call.canonical]
    change ready.regs.set .rsp (ready.regs.get .rsp - 8#64) = _
    rw [readySP, show ready.regs = _ from congrArg Cpu.regs effect]
  refine ⟨_, _, ⟨path.append (NativePath.ofDirect awake native), by simp [count], ?_,
    native.pc.trans jump, native.returnWord.trans link, regs, native.live, ?_⟩⟩
  · rw [observed, readyPC, seedCallAccess, readySP]
  unfold seedCall
  rw [direct_call _ _ awake call.canonical]
  change ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) (ready.rip + 5#64) = _
  rw [readySP, link, (congrArg Cpu.mem effect)]

end Crypto.Ed25519.PointMul.X86_64
