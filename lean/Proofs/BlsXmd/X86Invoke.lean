import Proofs.BlsXmd.X86ScalarEntry
import Proofs.BlsXmd.X86AcceleratedEntry
import Proofs.BlsXmd.X86Call

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.Imported (paddingBlockCount)
open Crypto.BlsXmd.ARM64 (vector_bytes)
section InstructionCount
open Crypto.X86_64.SHA

def loopSteps (n : Nat) : Nat :=
  (blockTest.length + compressionInstructions.length + advanceLoop.length) * n + blockTest.length

private theorem loop_length (n : Nat) : (blockLoopCode n).length = loopSteps n := by
  induction n with
  | zero => simp only [blockLoopCode, loopSteps, Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
    simp only [blockLoopCode, List.length_append, ih, loopSteps, Nat.mul_succ]
    rw [Nat.add_comm _ (_ * n + _), Nat.add_right_comm]

def hardwareSteps (n : Nat) : Nat :=
  (paddingCode (ByteArray.mk (Array.replicate n 0))).length + readInitialState.length +
    (loopSteps (n / 64) + paddingTest.length + paddingSwitch.length +
      loopSteps (if n % 64 < 56 then 1 else 2) + paddingTest.length +
      digestInterleave.length + digestReturn.length)

theorem hardware_length (input : ByteArray) :
    (nativeCallCode input).length = hardwareSteps input.size := by
  let n := input.size
  have bytes : (ByteArray.mk (Array.replicate n 0)).size = n := Array.size_replicate
  simp only [hardwareSteps, nativeCallCode, preparedCallCode, preparedLoopsCode, List.length_append,
    loop_length, paddingCode, paddingBlockCount, show (ByteArray.mk (Array.replicate input.size 0)).size = input.size from bytes]

end InstructionCount


def hashSteps (i : Image) (n : Nat) :=
  if i.accelerated then hardwareSteps n else Crypto.X86_64.callSteps n

theorem HashRun.steps (run : HashRun c a s t ev) : ev.length = hashSteps c.image a.size := by
  cases run with
  | scalar slow ran => rw [ran.steps, hashSteps, slow, if_neg (by decide)];rfl
  | sha fast ran =>
    have count := congrArg List.length ran.tape
    rw [List.length_map] at count
    rw [List.length_map,count,hashSteps,fast,if_pos rfl]
    exact hardware_length _

theorem digest_bytes (m : Mem) (p : Val) (h : digestAt (byteView m) p =
    (Crypto.Reference.sha256 (Crypto.BlsXmd.packet a)).2) (bound : a.size < 2^61) :
    Holds (byteView m) p (sha a) := by
  rw [← digest_eq a bound]
  apply vector_bytes
  have hh : digestAt (byteView m) p = Crypto.Reference.digest a := by
    simpa only [Crypto.Reference.sha256,Crypto.BlsXmd.packet,if_neg (Nat.not_le.mpr bound)] using h
  rw [← hh]
  apply Vector.ext
  intro i hi
  simp [Crypto.ARM64.Imported.memoryBytes32,digestAt,_root_.AES128GHASH.RV64.octets]

theorem Prepared.invoke (p : Prepared c sp w s site a) (win : Window c sp w)
    (ready : Loaded c s) :
    ∃ out log, Path c s log out ∧ HashRun c a s out log ∧ HashReturn s out ∧
      Holds (byteView out.mem) (addr w.base site.outOff) (sha a) := by
  have dispatch : ∃ out log, HashRun c a s out log ∧ digestAt (byteView out.mem) (s.regs.get .rsi) =
      (Crypto.Reference.sha256 (Crypto.BlsXmd.packet a)).2 := by
    cases speed : c.image.accelerated with
    | false => exact p.scalar win ready speed
    | true => exact p.fast win ready speed
  obtain ⟨out,log,run,data⟩ := dispatch
  rw [p.output] at data
  exact ⟨out,log,.hash run (p.space win).2 (p.held win),run,run.result (p.space win).2,
    digest_bytes _ _ data p.fit.bounded⟩

#print axioms hardware_length
#print axioms HashRun.steps
#print axioms digest_bytes
#print axioms Prepared.invoke

end Crypto.BlsXmd.X86_64
