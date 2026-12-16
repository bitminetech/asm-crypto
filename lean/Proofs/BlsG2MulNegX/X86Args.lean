import Proofs.BlsG2MulNegX.X86Context

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG2MulNegX.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2MulNegXImage
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)

structure Args (s u : Cpu) : Prop where
  pc : u.rip = s.rip+16#64
  src : u.regs.get .rdi = s.regs.get .rdi
  dst : u.regs.get .rdx = s.regs.get .rsi
  key : u.regs.get .rsi = s.rip+42778#64
  pos : u.regs.get .rbx = s.regs.get .rsi
  neg : u.regs.get .rbp = s.regs.get .rdx
  stack : u.regs.get .rsp = s.regs.get .rsp
  memory : u.mem = s.mem
  live : u.ms = none

structure SignArgs (s u : Cpu) : Prop where
  pc : u.rip = s.rip+6#64
  src : u.regs.get .rdi = s.regs.get .rbx
  dst : u.regs.get .rsi = s.regs.get .rbp
  stack : u.regs.get .rsp = s.regs.get .rsp
  memory : u.mem = s.mem
  live : u.ms = none

private theorem move_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (move dst src) s =
      {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  simp [move, Crypto.Poly1305.X86_64.step_mov, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private theorem literal_effect (s : Cpu) (live : s.ms = none) :
    step literal s = {s with regs := s.regs.set .rsi (s.rip+42772#64),rip := s.rip+7#64} := by
  simp (config := {decide := true}) [literal,step,Op.lockIllegal,Operand.locked,Cpu.stopped,live,
    Cpu.setReg,Cpu.setRip,Ea.addr,Ea.offset,Value.writeView_q,x86ParameterDelta,BitVec.add_assoc,Scale.toVal]

theorem args_effect (s : Cpu) (live : s.ms = none) : Args s (execute arguments s) := by
  have a := move_effect s .rbx .rsi live
  let x := step (move .rbx .rsi) s
  have b := move_effect x .rbp .rdx (by rw [show x = _ from a];exact live)
  let y := step (move .rbp .rdx) x
  have c := literal_effect y (by rw [show y = _ from b];change x.ms = none;rw [show x = _ from a];exact live)
  let z := step literal y
  have d := move_effect z .rdx .rbx (by
    rw [show z = _ from c];change y.ms = none;rw [show y = _ from b]
    change x.ms = none;rw [show x = _ from a];exact live)
  change Args s (step (move .rdx .rbx) z)
  rw [d]
  constructor <;> simp (config := {decide := true}) only [show z = _ from c,show y = _ from b,show x = _ from a,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc,live] <;> rfl

theorem sign_effect (s : Cpu) (live : s.ms = none) : SignArgs s (execute changeSign s) := by
  constructor <;> simp (config := {decide := true}) [changeSign,move,execute,Crypto.Poly1305.X86_64.step_mov,
    live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setReg,Cpu.getReg,
    Value.writeView,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

theorem arg_events (s : Cpu) (live : s.ms = none) :
    parentTrace arguments s = [(s.rip,move .rbx .rsi,[]),(s.rip+3#64,move .rbp .rdx,[]),
      (s.rip+6#64,literal,[]),(s.rip+13#64,move .rdx .rbx,[])] := by
  simp (config := {decide := true}) [arguments,move,literal,parentTrace,step,Op.lockIllegal,
    Operand.locked,Cpu.stopped,live,Cpu.setReg,Cpu.setRip,Ea.addr,Ea.offset,Value.writeView_q,Regs.get_set_ne,
    Regs.get_set_same,BitVec.add_assoc,Scale.toVal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.getReg,Value.trunc_q,x86ParameterDelta]
  repeat first | constructor | rfl

theorem sign_events (s : Cpu) (live : s.ms = none) :
    parentTrace changeSign s = [(s.rip,move .rdi .rbx,[]),(s.rip+3#64,move .rsi .rbp,[])] := by
  simp (config := {decide := true}) [changeSign,move,parentTrace,Crypto.Poly1305.X86_64.step_mov,
    live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setReg,Cpu.getReg,
    Value.writeView,BitVec.add_assoc]
  repeat first | constructor | rfl

variable [BlsG2Double.X86_64.FeatureProfile]

def mulEvents (s : Cpu) : Trace := parentTrace arguments s ++
  [(s.rip+16#64,callAt 30 x86MulDelta,[⟨true,s.regs.get .rsp-8#64,8⟩])]
def negEvents (s : Cpu) : Trace := parentTrace changeSign s ++
  [(s.rip+6#64,callAt 41 negDelta,[⟨true,s.regs.get .rsp-8#64,8⟩])]

def first (base : Val) (s : Cpu) := called base 30 x86MulDelta (execute arguments s)
def second (base : Val) (s : Cpu) := called base 41 negDelta (execute changeSign s)

theorem mul_site {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base+14#64) (live : s.ms = none) (target : canonical (mulBase base) = true)
    (code : loaded instructions base s) (authority : CodeAuthority instructions base auth)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (family base) auth s (mulEvents s) (first base s) := by
  have a := args_effect s live
  have path := fragment_replay checked.2.1 pc code authority
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ a.live
  have next : (execute arguments s).rip = base + BitVec.ofNat 64 30 := by rw [a.pc,pc]; bv_omega
  have follow := child_call_replay (execute arguments s) 30 x86MulDelta next a.live target
    (path.keeps_code ⟨authority.code,authority.separate⟩ code) authority checked.2.2.1
    (by rw [checked.2.2.2.2.2.2];decide) (by decide) (by rw [a.stack];exact write)
  rw [a.pc,a.stack] at follow
  exact path.append follow

theorem neg_site {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base+35#64) (live : s.ms = none) (target : canonical (negBase base) = true)
    (code : loaded instructions base s) (authority : CodeAuthority instructions base auth)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (family base) auth s (negEvents s) (second base s) := by
  have a := sign_effect s live
  have path := fragment_replay checked.2.2.2.1 pc code authority
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ a.live
  have next : (execute changeSign s).rip = base + BitVec.ofNat 64 41 := by rw [a.pc,pc]; bv_omega
  have follow := child_call_replay (execute changeSign s) 41 negDelta next a.live target
    (path.keeps_code ⟨authority.code,authority.separate⟩ code) authority checked.2.2.2.2.1
    (by rw [checked.2.2.2.2.2.2];decide) (by decide) (by rw [a.stack];exact write)
  rw [a.pc,a.stack] at follow
  exact path.append follow

#print axioms mul_site
#print axioms neg_site
end Crypto.BlsG2MulNegX.X86_64
