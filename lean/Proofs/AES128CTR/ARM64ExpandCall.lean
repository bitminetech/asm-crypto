import Proofs.AES128CTR.ARM64ExpandExecution
import Proofs.AES128CTR.ARM64CallReturn
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded canRead_cells_eq read8_of_cell)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells savedRegister writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave enter_caller reserveLocals)
open Crypto.Reference (AES128Key aes128Expand)

def expandCallLocals : BitVec 12 := 240#12
def expandCallEntry (s : Arm64.State) : Arm64.State := runDecoded (callerEnter expandCallLocals) s
def expandCallBody (s : Arm64.State) : Arm64.State := runKeyExpansion (expandCallEntry s)
def executeExpandCall (s : Arm64.State) : Arm64.State := runDecoded (callerLeave expandCallLocals) (expandCallBody s)

def expandCallSlot (s : Arm64.State) (i : Fin 11) : BitVec 64 := s.readReg64 .x1 + (BitVec.ofNat 64 i.val <<< 6)

structure ExpandCallAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : savedFrame s &&& 15#64 = 0#64
  frameWrite : ∀ i : Fin 12, s.mem.canWrite (atByte (savedFrame s) (8 * i.val)) 8 = true
  frameRead : ∀ i : Fin 12, s.mem.canRead (atByte (savedFrame s) (8 * i.val)) 8 = true
  keyOutsideSave : ∀ i : Fin 16, 96 ≤ (atByte (s.readReg64 .x0) i.val - savedFrame s).toNat
  savedOutsideLocals : ∀ (i : Fin 12) (j : Fin 8),
    OutsideRawExpansion (expandCallEntry s) (atByte (atByte (savedFrame s) (8 * i.val)) j.val)
  savedOutsideSlot : ∀ (i : Fin 12) (j : Fin 8) (slot : Fin 11),
    64 ≤ (atByte (atByte (savedFrame s) (8 * i.val)) j.val - expandCallSlot s slot).toNat
  body : ExpandKeyAccess (expandCallEntry s)

theorem expand_call_entry_effect (s : Arm64.State) (access : ExpandCallAccess s) :
    let start := expandCallEntry s
    start.mem = frameMem s 96#64 ∧ start.sp = savedFrame s - expandCallLocals.zeroExtend 64 ∧
      start.readReg64 .x0 = s.readReg64 .x0 ∧ start.readReg64 .x1 = s.readReg64 .x1 ∧ start.status = s.status := by
  unfold expandCallEntry
  rw [enter_caller s expandCallLocals access.aligned access.frameAligned access.frameWrite]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem body_schedule (s : Arm64.State) : runKeyExpansion s = runScheduleRounds (expandScheduleEntry s) 11 := rfl

attribute [local irreducible] expandCallEntry runKeyExpansion

theorem expand_call_ref_with_status (s : Arm64.State) (key : AES128Key) (access : ExpandCallAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    let out := executeExpandCall s
    out.readReg64 .x0 = 0#64 ∧
    (∀ (r : Fin 11) (b : Fin 4), blockInPlanes (subWordPlanes out (expandCallSlot s r)) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand key) r.val (by omega)) ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
    (∀ p, 96 ≤ (p - savedFrame s).toNat → OutsideRawExpansion (expandCallEntry s) p →
      (∀ i : Fin 11, 64 ≤ (p - expandCallSlot s i).toNat) → out.mem.cells p = s.mem.cells p) := by
  let start := expandCallEntry s
  let ready := expandCallBody s
  obtain ⟨memory, stack, source, dest, live⟩ := expand_call_entry_effect s access
  have bytes (i : Fin 16) : start.mem.read8 (atByte (start.readReg64 .x0) i.val) = key[i].toBitVec := by
    rw [memory, source, ← encoded i]
    exact read8_of_cell _ (writeWords_outside _ _ _ _ _ (access.keyOutsideSave i))
  obtain ⟨keys, _, sp, status, _⟩ := key_expansion_body_ref start key access.body bytes
  have frame (p : BitVec 64) (off : OutsideRawExpansion start p) (away : ∀ i : Fin 11, 64 ≤ (p - expandCallSlot s i).toNat) :
      ready.mem.cells p = (frameMem s 96#64).cells p := by
    have slot (i : Fin 11) : 64 ≤ (p - (start.readReg64 .x1 + (BitVec.ofNat 64 i.val <<< 6))).toNat := by
      rw [dest]
      exact away i
    have result := key_expansion_body_cells start key access.body bytes p off slot
    exact result.trans (congrArg (fun m : Arm64.Memory => m.cells p) memory)
  have saved (i : Fin 12) (j : Fin 8) : ready.mem.cells (atByte (atByte (savedFrame s) (8 * i.val)) j.val) =
      (frameMem s 96#64).cells (atByte (atByte (savedFrame s) (8 * i.val)) j.val) :=
    frame _ (access.savedOutsideLocals i j) (access.savedOutsideSlot i j)
  have readable (i : Fin 12) : ready.mem.canRead (atByte (savedFrame s) (8 * i.val)) 8 = true := by
    rw [canRead_cells_eq ready.mem (frameMem s 96#64) _ _ (fun j hj => saved i ⟨j, hj⟩)]
    exact writeWords_canRead _ _ _ _ _ _ (access.frameRead i)
  have values (i : Fin 12) : ready.mem.read64 (atByte (savedFrame s) (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [read64_eq_of_cells _ (saved i)]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  obtain ⟨result, pc, outSP, running, mem, regs⟩ := caller_restores_with_status s ready expandCallLocals access.frameAligned readable values
    (sp.trans stack) (status.trans live)
  have zero : ready.readReg64 .x0 = 0#64 := by
    unfold ready expandCallBody
    rw [body_schedule]
    exact schedule_round_status (runScheduleRounds (expandScheduleEntry start) 10)
  refine ⟨result.trans zero, ?_, pc, outSP, running, regs, ?_⟩
  · intro r b
    have keys' := keys r b
    change blockInPlanes (subWordPlanes ready _) b = _ at keys'
    rw [dest] at keys'
    have planes : subWordPlanes (executeExpandCall s) (expandCallSlot s r) = subWordPlanes ready (expandCallSlot s r) := by
      funext lane
      change (runDecoded (callerLeave expandCallLocals) ready).mem.read64 _ = ready.mem.read64 _
      rw [mem]
    exact (congrArg (fun words => blockInPlanes words b) planes).trans keys'
  · intro p save raw slot
    change (runDecoded (callerLeave expandCallLocals) ready).mem.cells p = _
    rw [mem, frame p raw slot]
    exact writeWords_outside _ _ _ _ _ save

theorem expand_call_ref (s : Arm64.State) (key : AES128Key) (access : ExpandCallAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    let out := executeExpandCall s
    (∀ (r : Fin 11) (b : Fin 4), blockInPlanes (subWordPlanes out (expandCallSlot s r)) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand key) r.val (by omega)) ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
    (∀ p, 96 ≤ (p - savedFrame s).toNat → OutsideRawExpansion (expandCallEntry s) p →
      (∀ i : Fin 11, 64 ≤ (p - expandCallSlot s i).toNat) → out.mem.cells p = s.mem.cells p) :=
  (expand_call_ref_with_status s key access encoded).2

end Crypto.AES128CTR.ARM64
