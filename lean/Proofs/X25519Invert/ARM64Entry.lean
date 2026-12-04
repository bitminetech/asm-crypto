import Proofs.X25519Invert.ARM64Return

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (savedFrame)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem enteredState)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append
  fragment_replay checkStraightLine_permitted)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

def reserved (s : Arm64.State) : Arm64.State := runDecoded (callerEnter 64) s

structure SaveAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : savedFrame s &&& 15#64 = 0#64
  frameWritable : ∀ i : Fin 12, s.mem.canWrite (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem reserved_effect (s : Arm64.State) (access : SaveAccess s) :
    let out := reserved s
    out.mem = frameMem s 96#64 ∧ out.sp = savedFrame s - 64#64 ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.status = s.status ∧ out.pc = s.pc + 32#64 := by
  unfold reserved
  rw [enter_caller s 64 access.aligned access.frameAligned access.frameWritable]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  change s.pc + 28#64 + 4#64 = s.pc + 32#64
  rw [BitVec.add_assoc]
  rfl

theorem entry_effect (s : Arm64.State) (saved : SaveAccess s)
    (access : InitializeAccess (reserved s)) :
    let out := runDecoded entry s
    out.sp = savedFrame s - 64#64 ∧
    out.mem = storeWords
      (storeWords (frameMem s 96#64) out.sp (readWords (frameMem s 96#64) (s.readReg64 .x1)))
      (out.sp + 32#64) (⟨1, 0, 0, 0⟩ : Words) ∧
      out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = 254#64 ∧
      out.status = s.status ∧ out.pc = s.pc + 68#64 := by
  obtain ⟨mem, stack, destination, source, live, pc⟩ := reserved_effect s saved
  obtain ⟨writes, sp, out, index, status, control⟩ := initialize_body (reserved s) access
  rw [split_entry, run_append]
  change (runDecoded initializeBody (reserved s)).sp = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨sp.trans stack, ?_, out.trans destination, index, status.trans live, ?_⟩
  · simp only [reserved] at writes sp mem source
    rw [writes, sp, mem, source]
  · calc
      (runDecoded initializeBody (reserved s)).pc = (reserved s).pc + 36#64 := control
      _ = s.pc + 32#64 + 36#64 := congrArg (· + 36#64) pc
      _ = s.pc + 68#64 := BitVec.add_assoc ..

theorem entry_trace {base : BitVec 64} (s : Arm64.State) (pc : s.pc = base)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (saved : SaveAccess s) (access : InitializeAccess (reserved s)) :
    LinkedReplay base s (decodedEvents entry s) (runDecoded entry s) := by
  have state := entry_effect s saved access
  have after : (runDecoded entry s).status = .Running := state.2.2.2.2.1.trans live
  obtain ⟨events, path⟩ := fragment_replay fragments.1 (by simpa using pc) loaded after
  have linked := LinkedReplay.ofLocal (routine := .invert) path (checkStraightLine_permitted fragments.1)
  exact path.decoded_events ▸ linked

theorem entry_replay {base : BitVec 64} (s : Arm64.State) (pc : s.pc = base)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (saved : SaveAccess s) (access : InitializeAccess (reserved s)) :
    ∃ events, LinkedReplay base s events (runDecoded entry s) :=
  ⟨_, entry_trace s pc loaded live saved access⟩

end Crypto.X25519.Invert.ARM64
