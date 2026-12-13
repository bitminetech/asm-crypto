import Proofs.AES128CTR.X86SboxRegisters

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (address_delta region_store_delta)
open Crypto.HMACSHA256.X86_64 (releaseFrame release_step)

def sboxReserve : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 320#64), 7⟩
def sboxRelease : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 320#64), 7⟩

def sboxClear : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def sboxReleaseCode : List Instr := [sboxClear, sboxRelease]

def sboxCleared (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rax 0#64, rip := s.rip + 2#64
           flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 1 } }

theorem sbox_clear_effect (s : Cpu) (live : s.ms = none) : step sboxClear s = sboxCleared s := by
  rw [sboxClear, step_xor_reg_reg _ _ _ live]
  simp [sboxCleared, Value.trunc, Value.writeView, Size.mask]

theorem sbox_release_effect (s : Cpu) (live : s.ms = none) :
    execute sboxReleaseCode s = releaseFrame (sboxCleared s) 320#64 7 := by
  change step sboxRelease (step sboxClear s) = _
  rw [sbox_clear_effect s live]
  exact release_step _ _ _ live

theorem sbox_frame_bound :
    (sboxInstructions.take 5).mapM decodeChunk = some (leafEnterCode ++ [sboxReserve]) ∧
    (sboxInstructions.drop 524).mapM decodeChunk = some (sboxReleaseCode ++ leafLeaveCode) := by
  decide +kernel

def sboxStack (s : Cpu) : Val := leafStack s - 320#64
def sboxEnter (s : Cpu) : Cpu := step sboxReserve (execute leafEnterCode s)
def sboxAtRestore (s : Cpu) : Cpu := execute sboxReleaseCode (executeSboxBody (sboxEnter s))
def executeSbox (s : Cpu) : Cpu := execute leafLeaveCode (sboxAtRestore s)

private theorem sbox_reserve_effect (s : Cpu) (live : s.ms = none) :
    step sboxReserve s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 320#64)
      flags := Flags.sub .q (s.regs.get .rsp) 320#64 s.flags
      rip := s.rip + 7#64} := by
  rw [sboxReserve, step_sub_reg_imm _ _ _ live, Value.writeView_q]
  simp [Cpu.getReg, Flags.subResult]

theorem sbox_enter_effect (s : Cpu) (live : s.ms = none) :
    let out := sboxEnter s
    out.mem = leafSaveMemory s ∧ out.regs.get .rsp = sboxStack s ∧ out.regs.get .rdi = s.regs.get .rdi ∧
      out.rip = s.rip + 15#64 ∧ out.ms = none := by
  let saved := execute leafEnterCode s
  have prologue := bitslice_leaf_enter s live
  change saved = _ at prologue
  have ready : saved.ms = none := (congrArg Cpu.ms prologue).trans live
  dsimp only [sboxEnter]
  rw [sbox_reserve_effect saved ready, prologue]
  simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne, live,
    sboxStack, BitVec.add_assoc, BitVec.reduceAdd, and_self]

structure SboxLeafSeparation (s : Cpu) : Prop where
  dataOutsideFrame : ∀ (i j : Fin 8), 352 ≤
    ((laneAddress (s.regs.get .rdi) i + BitVec.ofNat 64 j.val) - sboxStack s).toNat
  savedOutsideData : ∀ (i : Fin 5) (j : Fin 8), 64 ≤
    ((leafStack s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - s.regs.get .rdi).toNat

private theorem sbox_frame_outside_scratch (s : Cpu) (i : Fin 5) (j : Fin 8) :
    320 ≤ ((leafStack s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - sboxStack s).toNat := by
  have origin : sboxStack s + 320#64 = leafStack s := BitVec.sub_add_cancel _ _
  rw [← origin, BitVec.add_assoc, BitVec.add_assoc, address_delta]
  have fits : ∀ (i : Fin 5) (j : Fin 8),
      320 ≤ (320#64 + (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)).toNat := by decide +kernel
  exact fits i j

attribute [local irreducible] execute executeSboxBody sboxEnter Mem.readSize leafSaveMemory

set_option maxHeartbeats 800000 in
theorem sbox_leaf_effect (s : Cpu) (live : s.ms = none) (apart : SboxLeafSeparation s)
    (code : canonicalSpan (s.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29))
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := executeSbox s
    (fun i : Fin 8 => out.mem.readSize .q (laneAddress (s.regs.get .rdi) i)) = substitute (sourcePlanes s) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r13 = s.regs.get .r13 ∧
      out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15 ∧ out.ms = none ∧
      (∀ r, r = .rbx ∨ r = .rbp → out.regs.get r = s.regs.get r) ∧
      (∀ p, 352 ≤ (p - sboxStack s).toNat → 64 ≤ (p - s.regs.get .rdi).toNat → out.mem.read p = s.mem.read p) := by
  let entered := sboxEnter s
  let body := executeSboxBody entered
  let ready := sboxAtRestore s
  obtain ⟨enterMem, enterSP, enterPtr, enterPC, enterLive⟩ := sbox_enter_effect s live
  have separate : SboxInputSeparation entered := by
    constructor
    intro i j
    rw [enterPtr, enterSP]
    exact Nat.le_trans (by decide : 320 ≤ 352) (apart.dataOutsideFrame i j)
  have canonicalCode : canonicalSpan (entered.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [enterPC, BitVec.add_assoc]
    exact code
  obtain ⟨value, frame⟩ := sbox_body_effect entered enterLive separate canonicalCode
  have input : sourcePlanes entered = sourcePlanes s := by
    funext i
    unfold sourcePlanes
    rw [enterMem, enterPtr]
    apply leaf_memory_word_outside
    intro j
    have fits : sboxStack s + BitVec.ofNat 64 320 = leafStack s := BitVec.sub_add_cancel _ _
    rw [← fits]
    exact region_store_delta _ _ _ _ _ (by decide : 320 + 32 ≤ 352) (apart.dataOutsideFrame i j)
  have release : ready = releaseFrame (sboxCleared body) 320#64 7 := by
    exact sbox_release_effect _ frame.running
  have readyMem : ready.mem = body.mem := by rw [release]; rfl
  have readyLive : ready.ms = none := (congrArg Cpu.ms release).trans frame.running
  have readySP : ready.regs.get .rsp = leafStack s := by
    rw [release]
    simp only [releaseFrame, sboxCleared, Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ (by decide : .rax ≠ GPR.rsp)]
    change (executeSboxBody entered).regs.get .rsp + 320#64 = leafStack s
    rw [frame.stack, show entered.regs.get .rsp = sboxStack s from enterSP,
      sboxStack, BitVec.sub_add_cancel]
  have saved (i : Fin 5) : ready.mem.readSize .q (ready.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) =
      leafSavedWord s i := by
    rw [readyMem, readySP]
    have preserved := sbox_body_read_outside entered enterLive separate canonicalCode
      (leafStack s + BitVec.ofNat 64 (8 * i.val))
      (fun j => ⟨by rw [enterSP]; exact sbox_frame_outside_scratch s i j,
        by rw [enterPtr]; exact apart.savedOutsideData i j⟩)
    rw [preserved, enterMem]
    exact leaf_saved_word s i
  have link := saved 4
  change ready.mem.readSize .q (ready.regs.get .rsp + 32#64) = s.mem.readSize .q (s.regs.get .rsp) at link
  have safe : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 32#64)) = true := by rwa [link]
  obtain ⟨sp, r15, r14, r13, r12, pc, mem, running⟩ := leaf_leave_effect ready readyLive safe
  dsimp only [executeSbox]
  refine ⟨?_, ?_, pc.trans link, r12.trans (saved 3), r13.trans (saved 2), r14.trans (saved 1), ?_, running, ?_, ?_⟩
  · funext i
    rw [mem, readyMem]
    have pointer := frame.output.trans enterPtr
    rw [← pointer]
    exact congrFun (value.trans (congrArg substitute input)) i
  · rw [sp, readySP, leafStack, show 40#64 = 32#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · have previous := saved 0
    change ready.mem.readSize .q (ready.regs.get .rsp + 0#64) = _ at previous
    exact r15.trans (by simpa only [BitVec.add_zero] using previous)
  · intro r keep
    have outside : GPR.rsp ≠ r := by rcases keep with rfl | rfl <;> decide
    have released : ready.regs.get r = body.regs.get r := by
      rw [release]
      have accumulator : GPR.rax ≠ r := by rcases keep with rfl | rfl <;> decide
      simp only [releaseFrame, sboxCleared, Regs.get_set_ne _ _ _ _ outside,
        Regs.get_set_ne _ _ _ _ accumulator]
    have enteredReg : entered.regs.get r = s.regs.get r := by
      let saved := execute leafEnterCode s
      have alive : saved.ms = none := by rw [show saved = _ from bitslice_leaf_enter s live]; exact live
      unfold entered sboxEnter
      change (step sboxReserve saved).regs.get r = _
      rw [sbox_reserve_effect saved alive, show saved = _ from bitslice_leaf_enter s live]
      simp only [Regs.get_set_ne _ _ _ _ outside]
    exact (leaf_leave_keeps_reg ready readyLive safe r keep).trans
      (released.trans ((sbox_body_keeps_nonvolatile entered r keep).trans enteredReg))
  · intro p stack output
    have scratch : 320 ≤ (p - entered.regs.get .rsp).toNat := by
      rw [enterSP]
      omega
    have outOfResult : 64 ≤ (p - entered.regs.get .rdi).toNat := by rwa [enterPtr]
    have afterStack : 32 ≤ (p - leafStack s).toNat := by
      rw [← show sboxStack s + BitVec.ofNat 64 320 = leafStack s from BitVec.sub_add_cancel _ _]
      exact region_store_delta _ _ _ _ _ (by decide) stack
    rw [mem, readyMem, sbox_body_outside entered enterLive separate canonicalCode p scratch outOfResult, enterMem]
    exact leaf_memory_outside s p afterStack

theorem sbox_leaf_zero (s : Cpu) (live : s.ms = none) (apart : SboxLeafSeparation s)
    (code : canonicalSpan (s.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29))
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    (executeSbox s).regs.get .rax = 0#64 := by
  let entered := sboxEnter s
  let body := executeSboxBody entered
  let ready := sboxAtRestore s
  obtain ⟨enterMem, enterSP, enterPtr, enterPC, enterLive⟩ := sbox_enter_effect s live
  have separate : SboxInputSeparation entered := by
    constructor
    intro i j
    rw [enterPtr, enterSP]
    exact Nat.le_trans (by decide : 320 ≤ 352) (apart.dataOutsideFrame i j)
  have canonicalCode : canonicalSpan (entered.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [enterPC, BitVec.add_assoc]
    exact code
  obtain ⟨value, frame⟩ := sbox_body_effect entered enterLive separate canonicalCode
  have release : ready = releaseFrame (sboxCleared body) 320#64 7 := by
    exact sbox_release_effect _ frame.running
  have readyMem : ready.mem = body.mem := by rw [release]; rfl
  have readyLive : ready.ms = none := (congrArg Cpu.ms release).trans frame.running
  have readySP : ready.regs.get .rsp = leafStack s := by
    rw [release]
    simp only [releaseFrame, sboxCleared, Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ (by decide : .rax ≠ GPR.rsp)]
    change (executeSboxBody entered).regs.get .rsp + 320#64 = leafStack s
    rw [frame.stack, show entered.regs.get .rsp = sboxStack s from enterSP,
      sboxStack, BitVec.sub_add_cancel]
  have saved (i : Fin 5) : ready.mem.readSize .q (ready.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) =
      leafSavedWord s i := by
    rw [readyMem, readySP]
    have preserved := sbox_body_read_outside entered enterLive separate canonicalCode
      (leafStack s + BitVec.ofNat 64 (8 * i.val))
      (fun j => ⟨by rw [enterSP]; exact sbox_frame_outside_scratch s i j,
        by rw [enterPtr]; exact apart.savedOutsideData i j⟩)
    rw [preserved, enterMem]
    exact leaf_saved_word s i
  have link := saved 4
  change ready.mem.readSize .q (ready.regs.get .rsp + 32#64) = s.mem.readSize .q (s.regs.get .rsp) at link
  have safe : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 32#64)) = true := by rwa [link]
  have status : ready.regs.get .rax = 0#64 := by
    rw [release]
    simp (config := {decide := true}) only [releaseFrame, sboxCleared, Regs.get_set_ne, Regs.get_set_same]
  exact (leaf_leave_keeps_rax ready readyLive safe).trans status

end Crypto.AES128CTR.X86_64
