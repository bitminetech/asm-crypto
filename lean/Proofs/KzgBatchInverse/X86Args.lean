import Proofs.KzgBatchInverse.X86Step
import Proofs.KzgBatchInverse.Site
import Proofs.BlsFp2Neg.X86Entry
import Proofs.BlsG1Mul.X86StandardChildCalls

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Kzg.BatchInverse.Image
set_option maxRecDepth 19000
set_option maxHeartbeats 3500000

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

def site : Site → Nat
  | .forward => 153
  | .invert => 215
  | .output => 295
  | .suffix => 346

def startPC : Site → Nat
  | .forward => 141
  | .invert => 206
  | .output => 283
  | .suffix => 334

def argSize : Site → Nat
  | .forward => 12
  | .invert => 9
  | .output => 12
  | .suffix => 12

def delta (adx : Bool) (c : Site) := match c with
  | .invert => inverseDelta adx
  | _ => mulDelta adx

def callCode (adx : Bool) : Site → List Instr
  | .forward => forwardCall adx
  | .invert => inverseCall adx
  | .output => outputCall adx
  | .suffix => suffixCall adx

def arguments : Site → List Instr
  | .forward => forwardArgs
  | .invert => inverseArgs
  | .output => outputArgs
  | .suffix => suffixArgs

def argCode : Site → List Instr
  | .forward => [⟨.lea .q .rdi (fromReg .rsp 0#64),4⟩,
      ⟨.lea .q .rsi (fromReg .r14 0#64),3⟩,
      ⟨.lea .q .rdx (fromReg .rsp 32#64),5⟩]
  | .invert => [⟨.lea .q .rdi (fromReg .rsp 0#64),4⟩,
      ⟨.lea .q .rsi (fromReg .rsp 32#64),5⟩]
  | .output => [⟨.lea .q .rdi (fromReg .r15 0#64),3⟩,
      ⟨.lea .q .rsi (fromReg .rsp 32#64),5⟩,
      ⟨.lea .q .rdx (fromReg .rsp 0#64),4⟩]
  | .suffix => [⟨.lea .q .rdi (fromReg .rsp 32#64),5⟩,
      ⟨.lea .q .rsi (fromReg .r14 0#64),3⟩,
      ⟨.lea .q .rdx (fromReg .rsp 0#64),4⟩]

theorem arg_bytes (c : Site) : arguments c = argCode c := by cases c <;> decide +kernel

theorem call_bytes (adx : Bool) (c : Site) :
    callCode adx c = [callAt (site c) (delta adx c)] := by
  cases c <;> cases adx <;> decide +kernel

def prepared (c : Site) (s : Cpu) :=
  let sp := s.regs.get .rsp
  let t := (s.regs.set .rdi (c.first sp (s.regs.get .r15))).set .rsi (c.second sp (s.regs.get .r14))
  let u := match c with | .invert => t | _ => t.set .rdx (c.third sp (s.regs.get .rdx))
  {s with regs := u, rip := s.rip + BitVec.ofNat 64 (argSize c)}

theorem prepare_effect (c : Site) (s : Cpu) (live : s.ms = none) :
    execute (arguments c) s = prepared c s := by
  rw [arg_bytes]
  cases c <;> simp (config := {decide := true}) (disch := simp [live])
    [prepared,Site.first,Site.second,Site.third,argCode,argSize,execute,lea_reg,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.X86_64
