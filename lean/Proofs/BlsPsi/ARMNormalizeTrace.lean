import Proofs.BlsPsi.ARMNormalize
import Proofs.BlsPsi.ARMLinked

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine_permitted run_append)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsPsi2.ARM64 (zeroPair storeZeros zero_many two_zero_rights zero_pair_event zeroStoreEvents)

private theorem zero_program (s : State) (n : Nat) :
    runDecoded (List.replicate n zeroPair) s = storeZeros s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ',run_append,ih,storeZeros]; rfl

private theorem zero_trace (s : State)
    (rights : ∀ (i : Nat), i < 6 → s.mem.canWrite (s.readReg64 .x12 + BitVec.ofNat 64 (8 * i)) 8 = true)
    (n : Nat) (fits : n ≤ 3) :
    decodedEvents (List.replicate n zeroPair) s = zeroStoreEvents s.pc s.sp (s.readReg64 .x12) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prior := zero_many s rights n (by omega)
    have pair := two_zero_rights prior rights (by omega)
    rw [List.replicate_succ',decodedEvents_append,ih (by omega),zero_program]
    change _ ++ [instructionObservation zeroPair (storeZeros s n)] = _
    rw [zero_pair_event _ pair.1 pair.2,prior.pc,prior.sp,prior.dst]
    rfl

private theorem one_args_trace (s : State) :
    decodedEvents oneArgs s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩,
       ⟨s.pc+8#64,s.pc+12#64,s.sp,s.sp,[]⟩] := by
  simp [oneArgs,decodedEvents,instructionObservation,dataAccesses,addImm,execInstWithSvc,execAddSubImm,
    evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]

private theorem zero_arg_trace (s : State) :
    decodedEvents [zeroArg] s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩] := by
  simp [zeroArg,decodedEvents,instructionObservation,dataAccesses,addImm,execInstWithSvc,execAddSubImm,
    evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write]

def normalizationEvents (base sp : Address) : List InstructionObservation :=
  let one := (oneArea base).base
  ([⟨base+264#64,base+268#64,sp,sp,[]⟩,⟨base+268#64,base+272#64,sp,sp,[]⟩,
      ⟨base+272#64,base+276#64,sp,sp,[]⟩] ++ copyEvents (base+276#64) sp one (sp+192#64) 3 ++
    [⟨base+300#64,base+304#64,sp,sp,[]⟩]) ++ zeroStoreEvents (base+304#64) sp (sp+240#64) 3

theorem normalization_events {base : Address} {s : State} (pc : s.pc = base+264#64)
    (access : NormalizeAccess base s) : decodedEvents normalizeCandidate s = normalizationEvents base s.sp := by
  have one := one_arguments s pc
  have copied := copy_one pc access
  have zero := zero_arguments (oneCopied s)
  have read (i : Fin 6) : (oneReady s).mem.canRead (pairSource (oneReady s)+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true := by
    rw [one.1.mem,one.2.1]; exact access.read i
  have write (i : Fin 6) : (oneReady s).mem.canWrite (pairTarget (oneReady s)+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true := by
    rw [one.1.mem,one.2.2]; exact access.writeLow i
  have d : (copiedRegion (pairTarget (oneReady s)) 6).Valid := by rw [one.2.2]; exact access.lower
  have r : (copiedRegion (pairSource (oneReady s)) 6).Valid := by rw [one.2.1]; exact access.constant
  have apart : (copiedRegion (pairTarget (oneReady s)) 6).Disjoint (copiedRegion (pairSource (oneReady s)) 6) := by
    rw [one.2.2,one.2.1]; exact access.separate
  have run_one : runDecoded (oneArgs ++ (List.replicate 3 copyPair).flatten) s = oneCopied s := by
    rw [run_append]; rfl
  have run_zero :
      runDecoded ((oneArgs ++ (List.replicate 3 copyPair).flatten) ++ [zeroArg]) s = zeroStarted s := by
    rw [run_append,run_one]; rfl
  rw [normalize_fragments,decodedEvents_append,run_zero,decodedEvents_append,run_one,decodedEvents_append]
  change ((decodedEvents oneArgs s ++ decodedEvents _ (oneReady s)) ++ _) ++ _ = _
  rw [one_args_trace,copy_prefix_events _ d r (.inr apart) read write 3 (by decide),zero_arg_trace,
    zero_trace _ (zero_started_rights pc access) 3 (by decide)]
  have loPC : (oneReady s).pc = base+276#64 := by rw [one.1.pc,pc,BitVec.add_assoc]; rfl
  have zeroPC : (oneCopied s).pc = base+300#64 := by rw [copied.pc,loPC,BitVec.add_assoc]; rfl
  have zeroStart : (zeroStarted s).pc = base+304#64 := by
    change (zeroReady (oneCopied s)).pc = _; rw [zero.1.pc,zeroPC,BitVec.add_assoc]; rfl
  have zeroSP : (zeroStarted s).sp = s.sp := zero.1.sp.trans (copied.stack.trans one.1.sp)
  have high : (zeroStarted s).readReg64 .x12 = s.sp+240#64 := by
    change pairTarget (zeroReady (oneCopied s)) = _
    rw [zero.2,copied.stack,one.1.sp]
  rw [pc,loPC,zeroPC,zeroStart,zeroSP,high,copied.stack,one.1.sp,one.2.1,one.2.2]
  simp only [normalizationEvents,BitVec.add_assoc]
  rfl

theorem normalize_serial (s : State) : runDecoded normalizeCandidate s = normalized s := by
  rw [normalize_fragments,run_append,run_append,run_append]
  change runDecoded _ (zeroStarted s) = _
  rw [zero_program]
  rfl

theorem normalize_linked {base : Address} {s : State} (pc : s.pc = base+264#64)
    (active : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (access : NormalizeAccess base s) :
    LinkedExecution (imageAt base) s (normalizationEvents base s.sp) (normalized s) := by
  have checkedNorm : checked 264 normalizeCandidate = true := by decide +kernel
  have serial := normalize_serial s
  have runs : (runDecoded normalizeCandidate s).status = .Running := by
    rw [serial]; exact (normalize_effect pc access).live.trans active
  obtain ⟨events,path⟩ := fragment_replay checkedNorm pc loaded runs
  rw [path.decoded_events,normalization_events pc access,serial] at path
  exact replay_linked (routine := Image.wrapper) path (checkStraightLine_permitted checkedNorm)

end Crypto.BlsPsi.ARM64
