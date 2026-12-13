import Proofs.Ed25519Verify.X86DecodeCall

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.SHA512Block.X86_64 (seedCall)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.X86_64.FieldReplay (decodeAt)
open private mov based adr mov_effect lea_based lea_relative from Proofs.Ed25519Sign.X86Stages

inductive Stage
  | hash | reduce | baseMul | keyMul | negateX | negateT | add | encode
  deriving DecidableEq

def Stage.start : Stage → Nat
  | .hash => 0xa2
  | .reduce => 0xc1
  | .baseMul => 0xd6
  | .keyMul => 0xef
  | .negateX => 0x11e
  | .negateT => 0x154
  | .add => 0x18a
  | .encode => 0x1a7

def Stage.site : Stage → Nat
  | .hash => 0xbc
  | .reduce => 0xd1
  | .baseMul => 0xea
  | .keyMul => 0x103
  | .negateX => 0x132
  | .negateT => 0x168
  | .add => 0x1a2
  | .encode => 0x1b3

def Stage.target : Stage → Nat
  | .hash => 0x2c0
  | .reduce => 0x350
  | .baseMul | .keyMul => 0x880
  | .negateX | .negateT => 0x1970
  | .add => 0xb00
  | .encode => 0x1080

def Stage.setup : Stage → List Instr
  | .hash => [based .rdi .rsp 480 8, adr .rsi 0x297, mov .rdx .rbp, based .rcx .rsp 384 8]
  | .reduce => [based .rsi .rsp 448 8, based .rdi .rsp 384 8]
  | .baseMul => [based .rdi .r12 32 5, adr .rsi 0x1a06, based .rdx .rsp 128 8]
  | .keyMul => [based .rdi .rsp 448 8, based .rsi .rsp 0 4, based .rdx .rsp 256 8]
  | .negateX => [based .rdi .rsp 576 8, based .rsi .rsp 256 8, based .rdx .rsp 0 4]
  | .negateT => [based .rdi .rsp 576 8, based .rsi .rsp 352 8, based .rdx .rsp 0 4]
  | .add => [based .rdi .rsp 128 8, based .rsi .rsp 256 8, based .rdx .rsp 384 8]
  | .encode => [based .rsi .rsp 0 4, based .rdi .rsp 384 8]

def Stage.delta (stage : Stage) := BitVec.ofNat 64 stage.target - BitVec.ofNat 64 (stage.site + 5)

def Stage.call (stage : Stage) := seedCall stage.delta

def Stage.ready (stage : Stage) (s : Cpu) := execute stage.setup s

def Stage.entry (stage : Stage) (s : Cpu) := step stage.call (stage.ready s)

def Stage.address (stage : Stage) (base : Val) := base + BitVec.ofNat 64 stage.target

def Stage.continuation (stage : Stage) (base : Val) := base + BitVec.ofNat 64 (stage.site + 5)

def Stage.args (stage : Stage) (base : Val) (s : Cpu) : Val × Val × Val × Val :=
  let sp := s.regs.get .rsp
  let r12 := s.regs.get .r12
  let rdx := s.regs.get .rdx
  let rcx := s.regs.get .rcx
  match stage with
  | .hash => (sp + 480, base + 0x348, s.regs.get .rbp, sp + 384)
  | .reduce => (sp + 384, sp + 448, rdx, rcx)
  | .baseMul => (r12 + 32, base + 0x1ae8, sp + 128, rcx)
  | .keyMul => (sp + 448, sp, sp + 256, rcx)
  | .negateX => (sp + 576, sp + 256, sp, rcx)
  | .negateT => (sp + 576, sp + 352, sp, rcx)
  | .add => (sp + 128, sp + 256, sp + 384, rcx)
  | .encode => (sp + 384, sp, rdx, rcx)

def args (s : Cpu) : Val × Val × Val × Val :=
  (s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, s.regs.get .rcx)

structure Ready (stage : Stage) (base : Val) (before after : Cpu) : Prop where
  args : args after = stage.args base before
  rip : after.rip = base + BitVec.ofNat 64 stage.site
  sp : after.regs.get .rsp = before.regs.get .rsp
  memory : after.mem = before.mem
  live : after.ms = none
  saved : ∀ i : Fin 6, after.regs.get (Crypto.X86_64.savedReg i) =
    before.regs.get (Crypto.X86_64.savedReg i)

set_option maxRecDepth 12000 in
theorem Stage.decode (stage : Stage) :
    Crypto.Ed25519.PublicKey.X86_64.checkedFragment decode image stage.start stage.setup = true ∧
    decodeAt decode image stage.site = some stage.call := by
  cases stage <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem Stage.ready_effect (stage : Stage) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 stage.start) (live : s.ms = none) :
    Ready stage base s (stage.ready s) := by
  constructor
  all_goals
    cases stage <;>
      simp (config := {decide := true}) [Stage.ready, Stage.setup, Stage.start, Stage.site, Stage.args,
        execute, Crypto.Ed25519.Verify.X86_64.args, mov_effect, lea_based, lea_relative, Regs.get_set_ne, Regs.get_set_same,
        pc, live, BitVec.add_assoc]
  all_goals
    intro i
    fin_cases i <;> simp (config := {decide := true}) [Crypto.X86_64.savedReg, Regs.get_set_ne]

theorem Stage.enter_effect (stage : Stage) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 stage.start) (live : s.ms = none)
    (target : canonical (stage.address base) = true) :
    stage.entry s = {stage.ready s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (stage.continuation base)
      regs := (stage.ready s).regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := stage.address base} := by
  have ready := stage.ready_effect base s pc live
  have dest : (stage.ready s).rip + 5#64 + stage.delta = stage.address base := by
    rw [ready.rip, Stage.delta, Stage.address, BitVec.ofNat_add]
    bv_omega
  have jumped := direct_call (stage.ready s) stage.delta ready.live (dest.symm ▸ target)
  unfold Stage.entry Stage.call
  rw [show step (seedCall stage.delta) (stage.ready s) = _ from jumped, dest]
  simp [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, ready.sp, ready.memory, ready.rip,
    Stage.continuation, BitVec.ofNat_add, BitVec.add_assoc]


structure EnteredStage (stage : Stage) (base : Val) (s t : Cpu) : Prop where
  args : X86_64.args t = stage.args base s
  address : t.rip = stage.address base
  sp : t.regs.get .rsp = s.regs.get .rsp - 8#64
  link : t.mem.readSize .q (t.regs.get .rsp) = stage.continuation base
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)

theorem Stage.entered (stage : Stage) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 stage.start) (live : s.ms = none)
    (target : canonical (stage.address base) = true) :
    EnteredStage stage base s (stage.entry s) := by
  have ready := stage.ready_effect base s pc live
  have effect := stage.enter_effect base s pc live target
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ready.args, effect]
    simp (config := {decide := true}) only [X86_64.args, Regs.get_set_ne]
  · rw [effect]
  · rw [effect, Regs.get_set_same]
  · rw [effect, Regs.get_set_same]
    exact Crypto.X86_64.read64_write64 _ _ _
  · rw [effect]; exact ready.live
  · intro i
    rw [effect, ← ready.saved i]
    apply Regs.get_set_ne
    fin_cases i <;> decide

end Crypto.Ed25519.Verify.X86_64
