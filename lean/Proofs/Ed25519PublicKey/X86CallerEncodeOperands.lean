import Proofs.Ed25519PublicKey.X86CallerEncodeBranches

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (move move_effect)

private theorem encodeMove (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (encoderMov dst src) s = {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} :=
  move_effect s dst src live

private theorem encodeLea (s : Cpu) (dst src : GPR) (off len : Nat) (live : s.ms = none) :
    step (encoderLea dst src off len) s =
      {s with regs := s.regs.set dst (s.regs.get src + BitVec.ofNat 64 off), rip := s.rip + BitVec.ofNat 64 len} := by
  unfold encoderLea
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

private theorem encodeExponent (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rdx {ripRel := true, disp := 2350#64}, 7⟩ s =
      {s with regs := s.regs.set .rdx (s.rip + 7#64 + 2350#64), rip := s.rip + 7#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

def EncodeCall.destination (c : EncodeCall) (s : Cpu) : Val :=
  s.regs.get .rsp + match c with
  | .power => 0#64
  | .affineX | .freezeX => 32#64
  | .affineY | .freezeY => 64#64

def EncodeCall.firstInput (c : EncodeCall) (s : Cpu) : Val :=
  match c with
  | .power => s.regs.get .rsi + 64#64
  | .affineX => s.regs.get .rbp
  | .affineY => s.regs.get .rbp + 32#64
  | .freezeX | .freezeY => c.destination s

def EncodeCall.secondInput (c : EncodeCall) (s : Cpu) : Val :=
  match c with
  | .power => s.rip + 2370#64
  | .affineX | .affineY => s.regs.get .rsp
  | .freezeX | .freezeY => s.regs.get .rdx

def EncodeCall.savedOutput (c : EncodeCall) (s : Cpu) : Val :=
  match c with | .power => s.regs.get .rdi | _ => s.regs.get .rbx

def EncodeCall.savedPoint (c : EncodeCall) (s : Cpu) : Val :=
  match c with | .power => s.regs.get .rsi | _ => s.regs.get .rbp

structure EncodeArgumentValues (c : EncodeCall) (s t : Cpu) : Prop where
  dest : t.regs.get .rdi = c.destination s
  left : t.regs.get .rsi = c.firstInput s
  right : t.regs.get .rdx = c.secondInput s
  out : t.regs.get .rbx = c.savedOutput s
  point : t.regs.get .rbp = c.savedPoint s
  mem : t.mem = s.mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem powerEncoderArgs_values (s : Cpu) (live : s.ms = none) :
    EncodeArgumentValues .power s (encodeCallReady .power s) := by
  let a := step (encoderMov .rbx .rdi) s
  let b := step (encoderMov .rbp .rsi) a
  let c := step (encoderMov .rdi .rsp) b
  let d := step (encoderLea .rsi .rbp 64 4) c
  let target : Instr := ⟨.lea .q .rdx {ripRel := true, disp := 2350#64}, 7⟩
  have aShape := encodeMove s .rbx .rdi live
  have bShape := encodeMove a .rbp .rsi ((congrArg Cpu.ms aShape).trans live)
  have cShape := encodeMove b .rdi .rsp ((congrArg Cpu.ms bShape).trans ((congrArg Cpu.ms aShape).trans live))
  have cLive : c.ms = none := (congrArg Cpu.ms cShape).trans ((congrArg Cpu.ms bShape).trans
    ((congrArg Cpu.ms aShape).trans live))
  have dShape := encodeLea c .rsi .rbp 64 4 cLive
  have last := encodeExponent d ((congrArg Cpu.ms dShape).trans cLive)
  change EncodeArgumentValues .power s (step target d)
  rw [show step target d = _ from last, show d = _ from dShape, show c = _ from cShape,
    show b = _ from bShape, show a = _ from aShape]
  constructor <;> simp (config := {decide := true}) [EncodeCall.destination, EncodeCall.firstInput, EncodeCall.secondInput,
    EncodeCall.savedOutput, EncodeCall.savedPoint, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem affineEncoderArgs_values (s : Cpu) (live : s.ms = none) :
    EncodeArgumentValues .affineX s (encodeCallReady .affineX s) ∧
      EncodeArgumentValues .affineY s (encodeCallReady .affineY s) := by
  constructor
  · let a := step (encoderLea .rdi .rsp 32 5) s
    let b := step (encoderMov .rsi .rbp) a
    have x := encodeLea s .rdi .rsp 32 5 live
    have active : a.ms = none := (congrArg Cpu.ms x).trans live
    have y := encodeMove a .rsi .rbp active
    have z := encodeMove b .rdx .rsp ((congrArg Cpu.ms y).trans active)
    change EncodeArgumentValues .affineX s (step (encoderMov .rdx .rsp) b)
    rw [z, show b = _ from y, show a = _ from x]
    constructor <;> simp (config := {decide := true}) [EncodeCall.destination, EncodeCall.firstInput, EncodeCall.secondInput,
      EncodeCall.savedOutput, EncodeCall.savedPoint, Regs.get_set_same, Regs.get_set_ne]
  · let a := step (encoderLea .rdi .rsp 64 5) s
    let b := step (encoderLea .rsi .rbp 32 4) a
    have x := encodeLea s .rdi .rsp 64 5 live
    have active : a.ms = none := (congrArg Cpu.ms x).trans live
    have y := encodeLea a .rsi .rbp 32 4 active
    have z := encodeMove b .rdx .rsp ((congrArg Cpu.ms y).trans active)
    change EncodeArgumentValues .affineY s (step (encoderMov .rdx .rsp) b)
    rw [z, show b = _ from y, show a = _ from x]
    constructor <;> simp (config := {decide := true}) [EncodeCall.destination, EncodeCall.firstInput, EncodeCall.secondInput,
      EncodeCall.savedOutput, EncodeCall.savedPoint, Regs.get_set_same, Regs.get_set_ne]

private theorem freezeEncoderArgs_values (s : Cpu) (live : s.ms = none) (off : Nat) :
    let out := run (encodeFreezeArgs off) s
    out.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 off ∧
    out.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 off ∧ out.regs.get .rdx = s.regs.get .rdx ∧
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rbp = s.regs.get .rbp ∧ out.mem = s.mem := by
  let a := step (encoderLea .rdi .rsp off 5) s
  have first := encodeLea s .rdi .rsp off 5 live
  have second := encodeLea a .rsi .rsp off 5 ((congrArg Cpu.ms first).trans live)
  change let out := step (encoderLea .rsi .rsp off 5) a
    out.regs.get .rdi = _ ∧ out.regs.get .rsi = _ ∧ out.regs.get .rdx = _ ∧
      out.regs.get .rbx = _ ∧ out.regs.get .rbp = _ ∧ out.mem = _
  rw [second, show a = _ from first]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]

theorem encodeArgument_values (call : EncodeCall) (s : Cpu) (live : s.ms = none) :
    EncodeArgumentValues call s (encodeCallReady call s) := by
  cases call
  · exact powerEncoderArgs_values s live
  · exact (affineEncoderArgs_values s live).1
  · exact (affineEncoderArgs_values s live).2
  · obtain ⟨d, a, b, out, point, m⟩ := freezeEncoderArgs_values s live 32
    exact ⟨d, a, b, out, point, m⟩
  · obtain ⟨d, a, b, out, point, m⟩ := freezeEncoderArgs_values s live 64
    exact ⟨d, a, b, out, point, m⟩

structure EncodeBranchValues (c : EncodeCall) (s : Cpu) : Prop where
  dest : (encodeCallEntry c s).regs.get .rdi = c.destination s
  left : (encodeCallEntry c s).regs.get .rsi = c.firstInput s
  right : (encodeCallEntry c s).regs.get .rdx = c.secondInput s
  out : (encodeCallEntry c s).regs.get .rbx = c.savedOutput s
  point : (encodeCallEntry c s).regs.get .rbp = c.savedPoint s
  mem : (encodeCallEntry c s).mem =
    s.mem.writeSize .q (s.regs.get .rsp - 8#64) ((encodeCallReady c s).rip + 5#64)

theorem encodeBranch_values {call base auth s} (path : CallerEncodeBranch call base auth s) (live : s.ms = none) :
    EncodeBranchValues call s := by
  let before := encodeCallReady call s
  have args := encodeArgument_values call s live
  have ran := call_operands before call.disp path.direct.live path.direct.canonical
  have ptr : before.regs.get .rsp - 8#64 = s.regs.get .rsp - 8#64 := path.native.stack.symm.trans path.stack
  have point := pushed_preserves before call.disp path.direct.live path.direct.canonical .rbp (by decide)
  refine ⟨ran.1.trans args.dest, ran.2.1.trans args.left, ran.2.2.1.trans args.right,
    ran.2.2.2.1.trans args.out, point.trans args.point, ?_⟩
  rw [show (encodeCallEntry call s).mem = _ from ran.2.2.2.2.2, args.mem, ptr]

end Crypto.Ed25519.PublicKey.X86_64
