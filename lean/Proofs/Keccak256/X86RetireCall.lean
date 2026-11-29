import Proofs.Keccak256.X86Native

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView savedReg)
open Crypto.HMACSHA256.X86_64 (returnCode copyByte storeWord)
open EthLib.Cryptography.Hash.Keccak (RATE_256 keccak256)

def bodyCode (code : List Instr) (message : ByteArray) : List Instr :=
  initializeCode ++ fullBlocksCode code (message.size / RATE_256) ++
    finalBlockCode code (message.size % RATE_256) ++ exitCode.dropLast

theorem call_last (code : List Instr) (message : ByteArray) :
    callCode code message = bodyCode code message ++ [⟨.ret, 1⟩] := by
  have tail : exitCode = exitCode.dropLast ++ [⟨.ret, 1⟩] := by decide +kernel
  unfold callCode bodyCode
  simp only [List.append_assoc]
  exact congrArg (fun tail => initializeCode ++ (fullBlocksCode code (message.size / RATE_256) ++
    (finalBlockCode code (message.size % RATE_256) ++ tail))) tail

private def ordinary (i : Instr) : Bool := decide (i.op ≠ .ret)

private theorem permutation_ordinary {code : List Instr} (round : code.all ordinary = true) (n : Nat) :
    (permutationCode code n).all ordinary = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have latch : finishRound.all ordinary = true := by decide +kernel
    simp only [permutationCode, List.all_append, round, latch, ih, Bool.and_self]

private theorem block_ordinary {code : List Instr} (round : code.all ordinary = true) :
    (blockCode code).all ordinary = true := by
  have fixed : ([absorbSetup] ++ absorbPrefix 17 ++ preparePermutation).all ordinary = true := by decide +kernel
  have done : afterBlock.all ordinary = true := by decide +kernel
  rw [blockCode, List.all_append, List.all_append, fixed, done, permutation_ordinary round]
  rfl

private theorem loops_ordinary {code : List Instr} (round : code.all ordinary = true) (n : Nat) :
    (fullBlocksCode code n).all ordinary = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have guard : blockGuard.all ordinary = true := by decide +kernel
    simp only [fullBlocksCode, fullBlockCode, List.all_append, ih, guard, block_ordinary round, Bool.and_self]

private theorem tail_ordinary (n : Nat) : (tailCode n).all ordinary = true := by
  have setup : (tailZeroSetup ++ List.replicate 18 storeWord ++ tailCopySetup).all ordinary = true := by decide +kernel
  have suffix : suffixCode.all ordinary = true := by decide +kernel
  simp only [tailCode, List.all_append, setup, suffix, List.all_replicate, ordinary, copyByte, Instr.op]
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
theorem body_ordinary {code : List Instr} (identified : roundCode = some code) (message : ByteArray) :
    (bodyCode code message).all ordinary = true := by
  have checked : (roundCode.map fun code => code.all ordinary).getD false = true := by decide +kernel
  rw [identified] at checked
  have round : code.all ordinary = true := checked
  have entry : initializeCode.all ordinary = true := by decide +kernel
  have guard : blockGuard.all ordinary = true := by decide +kernel
  have stable : exitCode.dropLast.all ordinary = true := by decide +kernel
  simp only [bodyCode, finalBlockCode, List.all_append, entry, guard, stable, loops_ordinary round,
    tail_ordinary, block_ordinary round, Bool.and_self]

theorem native_call_from_grants {base : Val} {code : List Instr} (identified : roundCode = some code)
    (cpu : Cpu) (message : Crypto.Reference.ByteList) (entry : CallEntry base cpu message)
    (digestApart : ∀ i < 496, 32 ≤ (frameBase cpu + BitVec.ofNat 64 i - cpu.regs.get .rsi).toNat)
    (target : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true)
    (image : loaded base cpu) {authority : Authority} (codeGrant : ImageGrants authority base)
    (dataGrant : DataGranted authority (callCode code message.bytes) cpu) :
    let out := runRoundCode (callCode code message.bytes) cpu
    ∃ events, Execution base authority cpu (callCode code message.bytes) events out ∧
      runToReturn base (callCode code message.bytes).length cpu = some out ∧
      out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = cpu.regs.get .rsp + 8#64 ∧
      out.rip = cpu.mem.readSize .q (cpu.regs.get .rsp) ∧ out.ms = none ∧ out.flags.df = false ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = cpu.regs.get (savedReg i)) ∧
      memoryBytes32 (byteView out.mem) (cpu.regs.get .rsi) = (keccak256 message.bytes).map UInt8.toBitVec ∧
      ∀ p, 488 ≤ (p - frameBase cpu).toNat → 32 ≤ (p - cpu.regs.get .rsi).toNat →
        out.mem.read p = cpu.mem.read p := by
  obtain ⟨status, stack, ip, alive, direction, saved, digest, frame, path⟩ :=
    decoded_call_matches identified cpu message entry digestApart target
  obtain ⟨events, run⟩ := path.execute image codeGrant dataGrant entry.direction alive
  refine ⟨events, run, ?_, status, stack, ip, alive, direction, saved, digest, frame⟩
  have shape := call_last code message.bytes
  have steps := show Execution base authority cpu (bodyCode code message.bytes ++ [⟨.ret, 1⟩]) events _ by
    simpa only [← shape] using run
  have finish := steps.first_return rfl alive (body_ordinary identified message.bytes)
  simpa only [shape, List.length_append, List.length_singleton] using finish

end Crypto.Keccak256.X86_64
