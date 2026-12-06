import Proofs.AES128GCMAE.X86InitialTrace
import Proofs.AES128GCMAD.X86Expansion

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperStack workspace_address ivBuffer initialEvents
  initial_accesses nonceAccesses initialArgsAccesses clearBlockWords nonceCode firstEncryptionArgs clearedBlocks
  nonceFirst nonceLast nonceMemory cleared_blocks_effect nonce_effect first_encryption_args)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append DataPermitted)
open Crypto.X86_64 (Event DataByte ObservedByte read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (CtrRoutine observations DataGrants data_read_of_region data_write_of_region encryptPC)

private theorem initial_blocks_same : initialBlocks = Crypto.AES128GCMAE.X86_64.initialBlocks := by
  decide +kernel

private theorem initial_blocks_code : initialBlocks = (clearBlockWords ++ nonceCode) ++ firstEncryptionArgs :=
  initial_blocks_same.trans Crypto.AES128GCMAE.X86_64.initial_blocks_code

private theorem initial_trace (s : Cpu) (live : s.ms = none) :
    observations initialBlocks s = initialEvents s.rip (s.regs.get .rsp) (s.regs.get .rbp) := by
  rw [initial_blocks_same, Crypto.AES128GCMAE.X86_64.initial_trace s live]

private theorem working_write {base : Val} (call : Invocation base) (off width : Nat) (fits : off + width ≤ 824) :
    DataPermitted call.authority ⟨true, wrapperStack call.cpu + BitVec.ofNat 64 off, width⟩ := by
  rw [workspace_address, BitVec.add_assoc, ← show BitVec.ofNat 64 664 = 664#64 from rfl, ← BitVec.ofNat_add]
  exact stack_write call (664 + off) width (by omega)

set_option maxRecDepth 10000 in
private theorem initial_permissions {base : Val} (call : Invocation base) {s : Cpu}
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (iv : s.regs.get .rbp = call.cpu.regs.get .rsi) (live : s.ms = none) :
    DataGrants call.authority initialBlocks s := by
  apply grants_of_observations _ _ _ (by decide +kernel)
  intro event found a member
  rw [initial_trace s live, stack, iv] at found
  rcases initial_accesses found member with ⟨i, hi, rfl⟩ | ⟨group, found, belongs⟩ | ⟨group, found, belongs⟩
  · exact working_write call (704 + 8 * i) 8 (by omega)
  · simp only [nonceAccesses, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals obtain rfl := List.mem_singleton.mp belongs
    · simpa only [ivBuffer, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        data_read_of_region _ _ call.ivAccess.valid call.ivAccess.read 0 8 (by change 8 ≤ 12; decide)
    · exact data_read_of_region _ _ call.ivAccess.valid call.ivAccess.read 8 4 (by change 12 ≤ 12; decide)
    · exact working_write call 720 8 (by decide)
    · exact working_write call 728 4 (by decide)
    · exact working_write call 732 4 (by decide)
    · exact working_write call 800 8 (by decide)
    · exact working_write call 808 4 (by decide)
    · exact working_write call 812 4 (by decide)
  · simp only [initialArgsAccesses, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl
    · obtain rfl := List.mem_singleton.mp belongs
      exact working_write call 768 8 (by decide)
    · obtain rfl := List.mem_singleton.mp belongs
      exact working_write call 776 8 (by decide)
    · cases belongs
    · cases belongs

def initialPrepared (s : Cpu) : Cpu := execute initialBlocks s

def initializedBlockMemory (s : Cpu) : Mem :=
  let m := nonceMemory {s with mem := clearedBlocks s, rip := s.rip + 96#64}
  (m.writeSize .q (s.regs.get .rsp + 768#64) 0#64).writeSize .q (s.regs.get .rsp + 776#64) 0#64

set_option maxRecDepth 9800 in
private theorem initialized_shape (s : Cpu) (live : s.ms = none) :
    initialPrepared s = {s with
      regs := (((s.regs.set .rax (nonceFirst {s with mem := clearedBlocks s})).set
        .rdx (Value.trunc .d (nonceLast {s with mem := clearedBlocks s}))).set .rdi (s.regs.get .rsp)).set
        .rsi (s.regs.get .rsp + 704#64),
      mem := initializedBlockMemory s,
      rip := s.rip + 190#64} := by
  unfold initialPrepared
  rw [initial_blocks_code, execute_append, execute_append, cleared_blocks_effect _ live,
    nonce_effect _ (by exact live), first_encryption_args _ (by exact live)]
  simp (config := {decide := true}) only [initializedBlockMemory, nonceFirst, nonceLast, Regs.get_set_ne,
    BitVec.add_assoc, BitVec.reduceAdd]

structure FirstEncryptionReady {base : Val} (call : Invocation base) (before entry : Cpu) : Prop where
  live : entry.ms = none
  pc : entry.rip = encryptPC (aesBase base) 0
  rsp : entry.regs.get .rsp = wrapperStack call.cpu - 8#64
  schedule : entry.regs.get .rdi = wrapperStack call.cpu
  blocks : entry.regs.get .rsi = wrapperStack call.cpu + 704#64
  resume : entry.mem.readSize .q (entry.regs.get .rsp) = wrapperPC base 0x11d
  memory : entry.mem = (initializedBlockMemory before).writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x11d)
  work : WorkRegisters call entry

set_option maxRecDepth 11200 in
set_option maxHeartbeats 4600000 in
theorem initialize_blocks {base : Val} (call : Invocation base) {before s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (expanded : ExpansionResult call before s) :
    let entry := step CallSite.initial.instruction (initialPrepared s)
    ∃ obs, LinkedReplay (family base) call.authority s obs entry ∧ FirstEncryptionReady call s entry ∧
      obs = initialEvents (wrapperPC base 0x5a) (wrapperStack call.cpu) (call.cpu.regs.get .rsi) ++
        [(wrapperPC base 0x118, CallSite.initial.instruction, [⟨true, wrapperStack call.cpu - 8#64, 8⟩])] := by
  let p := initialPrepared s
  let entry := step CallSite.initial.instruction p
  have shape := initialized_shape s expanded.live
  have active : p.ms = none := (congrArg Cpu.ms shape).trans expanded.live
  have stack : p.regs.get .rsp = wrapperStack call.cpu := by
    rw [show p = _ from shape]
    simpa (config := {decide := true}) only [Regs.get_set_ne] using expanded.rsp
  have pc : p.rip = wrapperPC base CallSite.initial.offset := by
    rw [show p = _ from shape, expanded.returns, wrapper_pc_plus]
    rfl
  have valid : canonical (wrapperPC base CallSite.initial.target) = true := by
    have exactPC : wrapperPC base CallSite.initial.target = (Image.cipher .encrypt).address base + BitVec.ofNat 64 0 := by
      simp [wrapperPC, CallSite.target, Image.address, aesBase, CtrRoutine.address, CtrRoutine.offset,
        Crypto.AES128CTR.X86_64.encrypt4Offset, encryptOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [exactPC]
    exact (call.imagesAllowed (.cipher .encrypt)).code 0 (by decide +kernel) |>.1
  have checked := wrapper_fragment checked_fragments.2.2.2.2.2.1 expanded.returns
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (initial_permissions call expanded.rsp expanded.work.arguments.nonce expanded.live) active
  have entered := CallSite.initial.native pc ((call.images.kept call.imagesAllowed (start.append checked)) .wrapper)
    (call.imagesAllowed .wrapper) active valid (call_slot_write call stack)
  have effect := CallSite.initial.entered pc active valid
  have preserve : WorkRegisters call entry := by
    constructor
    · apply expanded.work.arguments.kept
      intro r held
      rw [show entry = _ from effect, show p = _ from shape]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at held
      rcases held with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [show entry = _ from effect, show p = _ from shape]
      exact expanded.work.count
  have ready : FirstEncryptionReady call s entry := by
    refine ⟨(congrArg Cpu.ms effect).trans active, ?_, ?_, ?_, ?_, ?_, ?_, preserve⟩
    · rw [show entry = _ from effect]
      simp [wrapperPC, CallSite.target, encryptPC, aesBase, Crypto.AES128CTR.X86_64.encrypt4Offset,
        encryptOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · rw [show entry = _ from effect, Regs.get_set_same, stack]
    · rw [show entry = _ from effect, show p = _ from shape]
      simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using expanded.rsp
    · rw [show entry = _ from effect, show p = _ from shape]
      simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, expanded.rsp]
    · rw [show entry = _ from effect, Regs.get_set_same, read64_write64]
      rfl
    · rw [show entry = _ from effect, stack, show p.mem = _ from congrArg Cpu.mem shape]
      rfl
  refine ⟨_, checked.append entered, ready, ?_⟩
  rw [initial_trace s expanded.live, expanded.returns, expanded.rsp, expanded.work.arguments.nonce, CallSite.event, pc, stack]
  rfl

end Crypto.AES128GCMAD.X86_64
