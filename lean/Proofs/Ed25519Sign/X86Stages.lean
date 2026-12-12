import Proofs.Ed25519Sign.Stage
import Proofs.Ed25519Sign.X86Image
import Proofs.SHA512Block.X86SeedDirectCall
import Proofs.Poly1305.X86CallerFrame
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.Ed25519.Sign.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.BlsFp2Neg.X86_64 (lea_reg move_effect)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall)
open Crypto.X86_64.FieldReplay (decodeAt)

private def mov (destination source : GPR) : Instr := ⟨.mov .q (.reg destination) (.reg source), 3⟩
private def based (destination source : GPR) (displacement : Val) (length : Nat) : Instr :=
  ⟨.lea .q destination {base := some source, disp := displacement}, length⟩

private abbrev stack (destination : GPR) := based destination .rsp
private def adr (destination : GPR) (displacement : Val) : Instr :=
  ⟨.lea .q destination {ripRel := true, disp := displacement}, 7⟩

def stageStart : Stage → Nat
  | .expand => 17
  | .publicMultiply => 38
  | .publicEncode => 62
  | .nonceHash => 80
  | .nonceReduce => 108
  | .nonceMultiply => 129
  | .nonceEncode => 157
  | .challengeHash => 175
  | .challengeReduce => 203
  | .challengeMultiply => 224
  | .unscale => 252
  | .scalarAdd => 281

def stageTarget : Stage → Nat
  | .expand => 944
  | .publicMultiply | .nonceMultiply => 2544
  | .publicEncode | .nonceEncode => 4592
  | .nonceHash | .challengeHash => 1072
  | .nonceReduce | .challengeReduce => 1216
  | .challengeMultiply | .unscale => 1456
  | .scalarAdd => 2432

def stageSetup : Stage → List Instr
  | .expand => [mov .rbx .rsi, mov .rbp .rdx, adr .r12 0x1bb2, mov .rsi .rsp]
  | .publicMultiply => [stack .rdi 0 4, adr .rsi 0x1c27, stack .rdx 352 8]
  | .publicEncode => [stack .rsi 96 5, stack .rdi 352 8]
  | .nonceHash => [stack .rdi 32 5, adr .rsi 0x454, mov .rdx .rbx, stack .rcx 128 8]
  | .nonceReduce => [stack .rsi 256 8, stack .rdi 128 8]
  | .nonceMultiply => [stack .rdi 256 8, adr .rsi 0x1bc8, stack .rdx 352 8]
  | .nonceEncode => [stack .rsi 64 5, stack .rdi 352 8]
  | .challengeHash => [stack .rdi 64 5, adr .rsi 0x3fd, mov .rdx .rbx, stack .rcx 192 8]
  | .challengeReduce => [stack .rsi 288 8, stack .rdi 192 8]
  | .challengeMultiply => [stack .rdi 0 4, stack .rsi 288 8, mov .rdx .r12, stack .rcx 320 8]
  | .unscale => [stack .rdi 320 8, based .rsi .r12 72 5,
      mov .rdx .r12, stack .rcx 128 8]
  | .scalarAdd => [stack .rdi 256 8, stack .rsi 128 8, mov .rdx .r12,
      based .rcx .rbp 32 4]

def stageSite (stage : Stage) := stageStart stage + ((stageSetup stage).map Instr.len).sum

private def decodesFrom (start : Nat) : List Instr → Prop
  | [] => True
  | i :: rest => decodeAt seedDecode image start = some i ∧ decodesFrom (start + i.len) rest

private instance (start : Nat) (code : List Instr) : Decidable (decodesFrom start code) := by
  induction code generalizing start with
  | nil => exact isTrue trivial
  | cons i rest ih =>
    unfold decodesFrom
    have := ih (start + i.len)
    infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem stage_decodes (stage : Stage) :
    decodesFrom (stageStart stage) (stageSetup stage) ∧
    decodeAt seedDecode image (stageSite stage) =
      some (seedCall (BitVec.ofNat 64 (stageTarget stage) - BitVec.ofNat 64 (stageSite stage + 5))) := by
  cases stage <;> decide +kernel

def save := callerEnter 488#64 7

def restore := returnCode 488#64 7

set_option maxRecDepth 10000 in
theorem frame_decodes :
    (image.take 7).mapM seedDecode = some save ∧
    (image.drop 66).mapM seedDecode = some restore := by
  decide +kernel

def arguments (s : Cpu) : Val × Val × Val × Val :=
  (s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, s.regs.get .rcx)

def stageArguments (stage : Stage) (s : Cpu) : Val × Val × Val × Val :=
  let message := s.regs.get .rbx
  let signature := s.regs.get .rbp
  let modulus := s.regs.get .r12
  let sp := s.regs.get .rsp
  match stage with
  | .expand => (s.regs.get .rdi, sp, s.regs.get .rdx, s.regs.get .rcx)
  | .publicMultiply => (sp, s.rip + 7218, sp + 352, s.regs.get .rcx)
  | .publicEncode => (sp + 352, sp + 96, s.regs.get .rdx, s.regs.get .rcx)
  | .nonceHash => (sp + 32, s.rip + 1120, message, sp + 128)
  | .nonceReduce => (sp + 128, sp + 256, s.regs.get .rdx, s.regs.get .rcx)
  | .nonceMultiply => (sp + 256, s.rip + 7127, sp + 352, s.regs.get .rcx)
  | .nonceEncode => (sp + 352, sp + 64, s.regs.get .rdx, s.regs.get .rcx)
  | .challengeHash => (sp + 64, s.rip + 1033, message, sp + 192)
  | .challengeReduce => (sp + 192, sp + 288, s.regs.get .rdx, s.regs.get .rcx)
  | .challengeMultiply => (sp, sp + 288, modulus, sp + 320)
  | .unscale => (sp + 320, modulus + 72, modulus, sp + 128)
  | .scalarAdd => (sp + 256, sp + 128, modulus, signature + 32)

private theorem lea_based (s : Cpu) (d r : GPR) (disp : Val) (len : Nat) (live : s.ms = none) :
    step (based d r disp len) s =
      {s with regs := s.regs.set d (s.regs.get r + disp), rip := s.rip + BitVec.ofNat 64 len} :=
  lea_reg s d r disp len live

private theorem mov_effect (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step (mov d r) s = {s with regs := s.regs.set d (s.regs.get r), rip := s.rip + 3#64} :=
  move_effect s d r live

private theorem lea_relative (s : Cpu) (d : GPR) (disp : Val) (live : s.ms = none) :
    step (adr d disp) s =
      {s with regs := s.regs.set d (s.rip + 7#64 + disp), rip := s.rip + 7#64} := by
  simp [adr, step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView_q]

set_option maxHeartbeats 4000000 in
theorem stage_arguments (stage : Stage) (s : Cpu) (live : s.ms = none) :
    let t := execute (stageSetup stage) s
    arguments t = stageArguments stage s ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧
    t.rip = s.rip + BitVec.ofNat 64 (((stageSetup stage).map Instr.len).sum) := by
  cases stage <;>
    simp (config := {decide := true}) [stageSetup, stageArguments, arguments,
      execute, mov_effect, lea_based, lea_relative, live, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]

theorem stage_saved_arguments (stage : Stage) (s : Cpu) (live : s.ms = none) :
    let t := execute (stageSetup stage) s
    (t.regs.get .rbx, t.regs.get .rbp, t.regs.get .r12) =
      match stage with
      | .expand => (s.regs.get .rsi, s.regs.get .rdx, s.rip + 7103)
      | _ => (s.regs.get .rbx, s.regs.get .rbp, s.regs.get .r12) := by
  cases stage <;>
    simp (config := {decide := true}) [stageSetup, execute, mov_effect, lea_based,
      lea_relative, live, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

#print axioms stage_decodes
#print axioms frame_decodes
#print axioms stage_arguments
#print axioms stage_saved_arguments

end Crypto.Ed25519.Sign.X86_64
