import Proofs.KzgCellChallenge.X86AcceleratedEntry
import Proofs.X86_64.Disclosure
import Proofs.KzgChallenge.HashDigest

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta paddingBlockCount)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.X86_64 (Event NativeSerial SameContext byteView platformState)
open Crypto.X86_64.SHA (stablePlatform nativeCallCode paddingCode preparedCallCode)
open Crypto.Kzg.FrFromDigest (digestAt)

def recordSHA (e : Crypto.X86_64.SHA.Event) : Event :=
  (e.observation.pc, e.instruction, e.observation.accesses)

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

private theorem hardware_length (input : ByteArray)  :
    (nativeCallCode input).length = hardwareSteps input.size := by
  have bytes : (ByteArray.mk (Array.replicate input.size 0)).size = input.size := Array.size_replicate
  simp only [hardwareSteps, nativeCallCode, preparedCallCode, preparedLoopsCode, List.length_append,
    loop_length, paddingCode, paddingBlockCount, bytes]

end InstructionCount

def hashSteps (i : Image) (n : Nat) : Nat :=
  if i.accelerated then hardwareSteps n else Crypto.X86_64.callSteps n

theorem stable_of_platform {a b : Cpu} (h : platformState a = platformState b) :
    stablePlatform a = stablePlatform b :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.2)) h

variable {i : Image} {base : Val} {c d : Invocation i base} {a b x y : Cpu} {l r : List Event}

inductive HashRun (c : Invocation i base) (a b : Cpu) : List Event → Prop where
  | scalar {trace : List Event} (slow : i.accelerated = false)
      (ran : NativeSerial (callTarget i base true) a b c.args.sha (c.args.input 0).bytes c.authority trace) :
      HashRun c a b trace
  | sha {trace : List Crypto.X86_64.SHA.Event} (fast : i.accelerated = true)
      (ran : Accelerated.Hash (callTarget i base true) a b c.args c.authority trace)
      (holds : ∀ p, Crypto.X86_64.SHA.protectedBytes (callTarget i base true) a (c.args.input 0).bytes p →
        c.scope.protected p)
      (stores : ∀ p, (Crypto.X86_64.SHA.borrowScope (callTarget i base true) a (c.args.input 0).bytes).exclusive p →
        c.scope.exclusive p) :
      HashRun c a b (trace.map recordSHA)

theorem HashRun.public (u : HashRun c a b l) (v : HashRun d x y r)
    (same : SameContext a x c.args.sha d.args.sha) : l = r := by
  cases u with
  | scalar slow first =>
    cases v with
    | scalar _ second => exact first.publicTrace.trans ((Crypto.X86_64.same_call_events same).trans second.publicTrace.symm)
    | sha fast => simp [slow] at fast
  | sha fast first =>
    cases v with
    | scalar slow => simp [fast] at slow
    | sha _ second =>
      exact congrArg (List.map recordSHA) (Accelerated.same_trace first second same.count same.stack same.input same.output same.link)

theorem HashRun.steps (u : HashRun c a b l) : l.length = hashSteps i c.args.sha.bytes.size := by
  cases u with
  | scalar slow ran => rw [ran.steps, hashSteps, slow, if_neg (by decide)]
  | sha fast ran =>
    have count := congrArg List.length ran.tape
    rw [List.length_map] at count
    rw [List.length_map, count, hashSteps, fast, if_pos rfl]
    exact hardware_length _

theorem HashRun.platform (u : HashRun c a b l) : stablePlatform b = stablePlatform a := by
  cases u with
  | scalar _ ran => exact stable_of_platform ran.platform
  | sha _ ran => exact ran.platform

structure HashReturn (a b : Cpu) : Prop where
  pc : b.rip = a.mem.readSize .q (a.regs.get .rsp)
  stack : b.regs.get .rsp = a.regs.get .rsp + 8
  dest : b.regs.get .rbx = a.regs.get .rbx
  work : b.regs.get .r13 = a.regs.get .r13
  live : b.ms = none
  frame : ∀ p, ¬(Crypto.X86_64.outputRegion a).Contains p → ¬(Crypto.X86_64.stackRegion a).Contains p →
    b.mem.read p = a.mem.read p

theorem HashRun.result (u : HashRun c a b l) (abi : HashABI c.args c.cpu a) : HashReturn a b := by
  cases u with
  | scalar _ ran =>
    exact ⟨ran.result.pc, ran.result.stack, ran.result.saved 0, ran.result.saved 3, ran.result.live, ran.result.frame⟩
  | sha _ ran =>
    refine ⟨ran.result.pc, ran.result.stack, ran.result.saved _ (.inl rfl),
      ran.result.saved _ (.inr (.inr (.inr (.inl rfl)))), ?_, ?_⟩
    · have alive := ran.result.live
      cases h : b.ms with
      | none => rfl
      | some => simp [Cpu.stopped, h] at alive
    · intro p data stack
      apply ran.result.frame
      · have outside : ¬(Crypto.X86_64.SHA.callMemory (callTarget i base true) a (c.args.input 0).bytes).frame.Contains p := by
          intro hit
          apply stack
          have available := ran.entry.stackAvailable
          change (a.regs.get .rsp - 136#64).toNat ≤ p.toNat ∧ p.toNat < (a.regs.get .rsp - 136#64).toNat + 136 at hit
          change (a.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (a.regs.get .rsp - 504#64).toNat + 512
          have bound := c.availableStack
          have avail : 504 ≤ (a.regs.get .rsp).toNat := by
            have endStack := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 64 (by omega)
            rw [abi.stack]
            change (c.cpu.regs.get .rsp - 64#64).toNat + 64 = _ at endStack
            omega
          have first := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 136 available
          have second := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 504 avail
          change (a.regs.get .rsp - 136#64).toNat + 136 = _ at first
          change (a.regs.get .rsp - 504#64).toNat + 504 = _ at second
          omega
        exact Nat.le_trans (show 128 ≤ 136 by decide)
          (caller_outside_delta _ ran.entry.memory.frameValid p outside)
      · intro j hj eq
        exact data (eq.symm ▸ caller_region_contains_offset _ ran.entry.memory.digestValid j hj)

theorem dispatch (c : Invocation i base) (abi : HashABI c.args c.cpu a) (loaded : HashLoaded i base a)
    (pc : a.rip = callTarget i base true) (live : a.ms = none)
    (encoded : EncodedByteList (byteView a.mem) (a.regs.get .rdi) c.args.sha)
    (ret : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true) :
    ∃ out events, HashRun c a out events ∧ digestAt (byteView out.mem) (a.regs.get .rsi) =
      (Crypto.Reference.sha256 c.args.sha).2 := by
  cases speed : i.accelerated with
  | false =>
    have code : Crypto.X86_64.ImageLoaded (callTarget i base true) a.mem := by
      simpa only [HashLoaded, hashBytes, callTarget, speed, Bool.false_eq_true, if_false, Crypto.X86_64.ImageLoaded] using loaded
    have grant := hash_resources c a speed abi code
    have entry := Crypto.HMACSHA256.X86_64.establish_sha_entry c.args.sha_layout (Nat.le_refl _)
      (c.args.extent_lt c.geometry.shaLength) c.geometry.shaLength encoded grant pc live ret
    obtain ⟨out, run⟩ := Crypto.X86_64.sha256_native_serial entry
    exact ⟨out, _, .scalar speed run, Crypto.Kzg.Challenge.digest_matches _ _ _ run.result.digest⟩
  | true =>
    obtain ⟨entry, holds, stores⟩ := Accelerated.resources c speed abi loaded pc live encoded ret
    obtain ⟨out, trace, ran⟩ := Accelerated.execute entry
    exact ⟨out, _, .sha speed ran holds stores, ran.digest⟩

-- XMM registers are volatile under the core System V ABI. The scalar
-- program additionally preserves their entire modeled contents.
def profilePlatform (i : Image) (s : Cpu) :=
  (Crypto.X86_64.SHA.stablePlatform s, if i.accelerated then none else some s.xmm)

theorem profile_platform {a b : Cpu} (i : Image) (h : platformState a = platformState b) :
    profilePlatform i a = profilePlatform i b := by
  have vectors : a.xmm = b.xmm := congrArg (fun p => p.2.2.1) h
  unfold profilePlatform
  rw [stable_of_platform h, vectors]

theorem HashRun.profile {i : Image} {base : Val} {c : Invocation i base} {a b : Cpu} {l : List Event}
    (u : HashRun c a b l) : profilePlatform i b = profilePlatform i a := by
  cases u with
  | scalar _ ran => exact profile_platform i ran.platform
  | sha fast ran => simp only [profilePlatform, fast, if_true, ran.platform]

#print axioms dispatch

end Crypto.Kzg.CellChallenge.X86_64
