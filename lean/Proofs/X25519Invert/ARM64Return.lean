import Proofs.X25519Invert.ARM64Finish
import Proofs.AES128CTR.ARM64CallReturn

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (caller_restores savedFrame)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister writeWords writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (callerLeave run_append fragment_replay checkStraightLine_permitted)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.X25519.Mul.ARM64 (nthWord)

structure SavedFrame (initial current : Arm64.State) : Prop where
  aligned : savedFrame initial &&& 15#64 = 0#64
  stack : current.sp = savedFrame initial - 64#64
  readable : ∀ i : Fin 12, current.mem.canRead (atByte (savedFrame initial) (8 * i.val)) 8 = true
  values : ∀ i : Fin 12, current.mem.read64 (atByte (savedFrame initial) (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)
  outsideOutput : ∀ (i : Fin 12) (j : Fin 8),
    32 ≤ (atByte (savedFrame initial) (8 * i.val) + BitVec.ofNat 64 j.val -
      current.readReg64 .x19).toNat

theorem return_effect (initial current : Arm64.State) (frame : SavedFrame initial current)
    (access : FinishAccess current) (live : current.status = initial.status) :
    let out := runDecoded finish current
    out.pc = initial.readReg64 .lr ∧ out.sp = initial.sp ∧ out.status = initial.status ∧
    out.mem = storeWords current.mem (current.readReg64 .x19) (accumulator current) ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)) := by
  let ready := runDecoded finishBody current
  obtain ⟨mem, sp, status, _⟩ := finish_body current access
  have stores : ready.mem = writeWords current.mem (current.readReg64 .x19) (nthWord (accumulator current)) 4 := by
    rw [mem]
    simp [storeWords, writeWords, nthWord]
  have readable (i : Fin 12) : ready.mem.canRead (atByte (savedFrame initial) (8 * i.val)) 8 = true := by
    rw [stores]
    exact writeWords_canRead _ _ _ _ _ _ (frame.readable i)
  have values (i : Fin 12) :
      ready.mem.read64 (atByte (savedFrame initial) (8 * i.val)) = initial.readReg64 (savedRegister i.val) := by
    rw [← frame.values i]
    apply read64_eq_of_cells
    intro j
    rw [stores]
    exact writeWords_outside _ _ _ _ _ (frame.outsideOutput i j)
  have frameSP : ready.sp = savedFrame initial - (64#12).zeroExtend 64 := sp.trans frame.stack
  obtain ⟨pc, stack, live', mem', regs⟩ :=
    caller_restores initial ready 64 frame.aligned readable values frameSP (status.trans live)
  rw [split_finish, run_append]
  exact ⟨pc, stack, live', mem'.trans mem, regs⟩

theorem return_trace {base : BitVec 64} (initial current : Arm64.State)
    (pc : current.pc = base + 0x80#64)
    (loaded : (image base).CodeLoaded current.mem) (frame : SavedFrame initial current)
    (access : FinishAccess current) (live : current.status = initial.status)
    (initialLive : initial.status = .Running) :
    LinkedReplay base current (decodedEvents finish current) (runDecoded finish current) := by
  have latest := (return_effect initial current frame access live).2.2.1.trans initialLive
  obtain ⟨events, raw⟩ := fragment_replay fragments.2.2.2.2.2.2.2 pc loaded latest
  have linked := LinkedReplay.ofLocal (routine := .invert) raw (checkStraightLine_permitted fragments.2.2.2.2.2.2.2)
  exact raw.decoded_events ▸ linked

theorem return_replay {base : BitVec 64} (initial current : Arm64.State)
    (pc : current.pc = base + 0x80#64)
    (loaded : (image base).CodeLoaded current.mem) (frame : SavedFrame initial current)
    (access : FinishAccess current) (live : current.status = initial.status)
    (initialLive : initial.status = .Running) :
    ∃ events, LinkedReplay base current events (runDecoded finish current) :=
  ⟨_, return_trace initial current pc loaded frame access live initialLive⟩

end Crypto.X25519.Invert.ARM64
