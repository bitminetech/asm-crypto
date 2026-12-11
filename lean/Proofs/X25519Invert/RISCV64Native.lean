import Proofs.X25519Invert.RISCV64Frame
import Proofs.RISCV64.RegionPermissions

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access InRegion)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Mul.Standard.RISCV64 (nthWord)
open Crypto.HMACSHA256 (regionSlice)

def bodyEnd (s : CPU) := runLoop 254 (by decide) (entryHead s)
def boundary (s : CPU) := execute restore (execute finish (bodyEnd s))

def boundaryEvents (s : CPU) : List (List Access) :=
  (((observations save s ++ observations initializeBody (execute save s)) ++ loopEvents 254 (by decide) (entryHead s)) ++
    observations finish (bodyEnd s)) ++ observations restore (execute finish (bodyEnd s))

private theorem code_position (base disp : Addr) (s : CPU) (pc : s.pc = base + disp) :
    s.pc = Routine.invert.address base + disp := by
  simpa only [Routine.address, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc

private theorem after_save (s : CPU) :
    (execute save s).mem = writeWords s.mem (s.reg 2#5 - 176#64 + 64#64) (fun i => s.reg savedRegs[i]!) 13 :=
  (saved_effect s).2.2.1

private theorem finish_data {base : Addr} {initial current : CPU} {trace : List (List Access)}
    (r : EntryRegions initial) (path : LinkedReplay base initial trace current) (stack : StackGrants current)
    (sp : current.reg 2#5 = initial.reg 2#5 - 176#64) (dst : current.reg 9#5 = initial.reg 11#5) :
    DataGrants finish current := by
  rw [finish_split]
  have inputAlign (i : Nat) (hi : i < 4) : (current.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)).toNat % 8 = 0 := by
    apply aligned_delta _ stack.aligned
    have fits : 32 + 8 * i < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    omega
  have outputAlign (i : Nat) (hi : i < 4) : (current.reg 9#5 + BitVec.ofNat 64 (0 + 8 * i)).toNat % 8 = 0 := by
    rw [dst]
    apply aligned_delta _ r.outputAligned
    have fits : 0 + 8 * i < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    omega
  have input (i : Nat) (hi : i < 4) : current.mem.canRead (current.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)) 8 = true := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have limb : InRegion (current.reg 2#5 + 32#64) 32
        (current.reg 2#5 + 32#64 + BitVec.ofNat 64 (8 * i)) .double :=
      ⟨8 * i, by change 8 * i + 8 ≤ 32; omega, by change 8 * i % 8 = 0; omega, rfl⟩
    exact limb.readable stack.accumRead
  have output (i : Nat) (hi : i < 4) : current.mem.canWrite (current.reg 9#5 + BitVec.ofNat 64 (0 + 8 * i)) 8 = true := by
    rw [dst, path.canWrite_eq]
    exact caller_region_write _ _ r.outputValid r.outputWrite _ _ (by change _ ≤ 32; omega)
  exact copy_grants current 2#5 9#5 32 0 2 4 4 (by decide) (by decide) inputAlign outputAlign input output (by
    intro i hi j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using output_separation initial current r sp dst i hi j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem ready_frame (s current : CPU) (r : EntryRegions s) (body : BodyFrame (entryHead s) current)
    (sp : current.reg 2#5 = s.reg 2#5 - 176#64) (dst : current.reg 9#5 = s.reg 11#5) :
    let ready := execute finish current
    (∀ i < 13, (savedAddress ready i).toNat % 8 = 0) ∧
      (∀ i < 13, ready.mem.canRead (savedAddress ready i) 8 = true) ∧
      (∀ i : Fin 13, ready.mem.read64 (savedAddress ready i.val) = s.reg savedRegs[i.val]!) := by
  let ready := execute finish current
  obtain ⟨writes, copySP, _⟩ := finish_effect current (output_separation s current r sp dst)
  have readySP : ready.reg 2#5 = s.reg 2#5 - 176#64 := copySP.trans sp
  have offset (i : Nat) : savedAddress ready i = (fullStack s).base + BitVec.ofNat 64 (128 + 8 * i) := by
    unfold savedAddress
    rw [readySP, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 64 = 64#64 by rfl, saved_base,
      BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 by rfl, ← BitVec.ofNat_add]
  have same (i : Nat) (fits : i < 13) (j : Fin 8) :
      ready.mem.cells (savedAddress ready i + BitVec.ofNat 64 j.val) =
        (execute save s).mem.cells (savedAddress ready i + BitVec.ofNat 64 j.val) := by
    have saved := saved_address_inside s ready r readySP i fits j
    have outside : ¬(resultRegion s).Contains (savedAddress ready i + BitVec.ofNat 64 j.val) := by
      intro inside
      obtain ⟨n, bound, loc⟩ := saved
      apply r.outputSeparate _ ⟨?_, inside⟩
      rw [loc]
      exact on_stack s r _ (by omega)
    rw [show ready.mem = _ from writes, dst, writeWords_outside _ _ _ _ _ (caller_outside_delta _ r.outputValid _ outside)]
    exact frame_cells s current r body _ saved
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [offset, show 128 + 8 * i = 8 * (16 + i) by omega]
    exact stack_aligned s r _
  · intro i hi
    apply Crypto.ARM64.Imported.caller_read_of_bytes
    intro j hj
    have inside : (fullStack s).Contains (savedAddress ready i + BitVec.ofNat 64 j) := by
      rw [offset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact on_stack s r _ (by omega)
    have readable := r.stackRead _ inside
    have h : (execute save s).mem.canRead (savedAddress ready i + BitVec.ofNat 64 j) 1 = true := by
      rw [after_save]
      exact writeWords_canRead _ _ _ _ _ _ readable
    refine (Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ ?_).trans h
    intro k hk
    have zero : k = 0 := by omega
    subst k
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same i hi ⟨j, hj⟩
  · intro i
    refine (read64_eq_of_cells _ (same i i.isLt)).trans ?_
    rw [after_save, offset, saved_base, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ _ _ i.isLt (by decide)

structure NativeResult (s out : CPU) : Prop where
  value : EthLib.Base.ByteOrder.ofLE (outputWords s out).bytes = representative (inputWords s).bytes
  success : out.reg 10#5 = 0
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg savedRegs[i.val]! = s.reg savedRegs[i.val]!
  outside : ∀ p, ¬(fullStack s).Contains p → ¬(resultRegion s).Contains p → out.mem.cells p = s.mem.cells p

private theorem body_outside (s out : CPU) (r : EntryRegions s) (frame : BodyFrame (entryHead s) out)
    (p : Addr) (outside : ¬(fullStack s).Contains p) : out.mem.cells p = s.mem.cells p := by
  let before := execute save s
  obtain ⟨_, sp, savedMem, _⟩ := saved_effect s
  obtain ⟨initialized, entrySP, _, _, _, _⟩ := initialization_effect before
  have position : before.reg 2#5 = (fullStack s).base + 64#64 := sp.trans (local_base s).symm
  have accum : 32 ≤ (p - (before.reg 2#5 + 32#64)).toNat := by
    rw [position, BitVec.add_assoc]
    exact stack_outside s r 96 32 (by decide) p outside
  have input : 32 ≤ (p - before.reg 2#5).toNat := by
    rw [position]
    exact stack_outside s r 64 32 (by decide) p outside
  have nested : 64 ≤ (p - (before.reg 2#5 - 64#64)).toNat := by
    rw [position, BitVec.add_sub_cancel]
    have hold := stack_outside s r 0 64 (by decide) p outside
    simpa [regionSlice] using hold
  have saved : 104 ≤ (p - (s.reg 2#5 - 176#64 + 64#64)).toNat := by
    rw [saved_base]
    exact stack_outside s r 128 104 (by decide) p outside
  have body : OutsideBody ((entryHead s).reg 2#5) p := by
    unfold OutsideBody
    rw [show (entryHead s).reg 2#5 = before.reg 2#5 from entrySP]
    exact ⟨nested, input, accum⟩
  rw [frame.outside p body, show (entryHead s).mem = _ from initialized, initializationWrites]
  rw [writeWords_outside _ _ _ _ _ accum,
    show before.mem = _ from savedMem, writeWords_outside _ _ _ _ _ saved]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem returned_result (s current : CPU) (r : EntryRegions s)
    (frame : BodyFrame (entryHead s) current)
    (stack : current.reg 2#5 = s.reg 2#5 - 176#64) (output : current.reg 9#5 = s.reg 11#5)
    (value : EthLib.Base.ByteOrder.ofLE (accumulator current).bytes = representative (inputWords s).bytes)
    (status : current.reg 10#5 = 0)
    (alignedReturn : (s.reg 1#5).toNat % 2 = 0) :
    NativeResult s (execute restore (execute finish current)) := by
  let ready := execute finish current
  let out := execute restore ready
  obtain ⟨writes, keptSP, _, keptStatus⟩ := finish_effect current (output_separation s current r stack output)
  obtain ⟨_, _, saveValues⟩ := ready_frame s current r frame stack output
  obtain ⟨finalMem, finalSP, finalPC, finalRegs⟩ := restore_effect ready
  have memory : out.mem = writeWords current.mem (s.reg 11#5) (nthWord (accumulator current)) 4 := by
    exact finalMem.trans (writes.trans (congrArg (fun p => writeWords current.mem p (nthWord (accumulator current)) 4) output))
  have result : outputWords s out = accumulator current := by
    unfold outputWords
    rw [memory_words_as_read, memory]
    exact read_written _ _ _
  have returns : out.pc = s.reg 1#5 := by
    have link : ready.mem.read64 (savedAddress ready 0) = s.reg 1#5 := saveValues 0
    rw [show out.pc = _ from finalPC, link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ alignedReturn
  have restored : out.reg 2#5 = s.reg 2#5 := by
    rw [show out.reg 2#5 = _ from finalSP, show ready.reg 2#5 = _ from keptSP, stack, BitVec.sub_add_cancel]
  refine ⟨result.symm ▸ value, ?_, returns, restored, ?_, ?_⟩
  · have notSP : (10#5 : Reg) ≠ 2#5 := by decide
    exact (finalRegs 10#5 notSP).trans (by
      have kept := restores_platform ready 10#5 (by decide)
      exact kept.trans (keptStatus.trans status))
  · intro i
    have notSP : savedRegs[i.val]! ≠ 2#5 := by fin_cases i <;> decide +kernel
    exact (finalRegs _ notSP).trans ((restored_value ready i).trans (saveValues i))
  · intro p outsideStack outsideResult
    change out.mem.cells p = _
    rw [memory, writeWords_outside _ _ _ _ _ (caller_outside_delta _ r.outputValid p outsideResult)]
    exact body_outside s current r frame p outsideStack

attribute [local irreducible] runLoop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem native_inverts {base : Addr} (s : CPU) (pc : s.pc = base) (aligned : base.toNat % 8 = 0)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s) (exponentLoaded : TableLoaded base s.mem)
    (r : EntryRegions s) (alignedReturn : (s.reg 1#5).toNat % 2 = 0) :
    ∃ out, LinkedReplay base s (boundaryEvents s) out ∧ NativeResult s out ∧ out = boundary s := by
  let before := execute save s
  let head := entryHead s
  let current := bodyEnd s
  let ready := execute finish current
  have onEntry : s.pc = Routine.invert.address base + BitVec.ofNat 64 0 :=
    code_position base 0#64 s (pc.trans (BitVec.add_zero base).symm)
  have first := fragment_replay boundary_decodes.1 onEntry code (rights.permits .invert) (entry_save_grants s r)
  obtain ⟨beforePC, beforeSP, _, saved⟩ := saved_effect s
  have beforeAt : before.pc = base + 28#64 := beforePC.trans (congrArg (· + 28#64) pc)
  have start := fragment_replay boundary_decodes.2.1 (code_position base _ before beforeAt) (first.keeps_code code)
    ((first.keeps_code_rights rights).permits .invert) (initialize_grants s r)
  have begin := first.append start
  obtain ⟨_, initSP, dst, _, index, initPC⟩ := initialization_effect before
  have loopPC : head.pc = base + 0x2e#64 := by
    change (execute initializeBody before).pc = _
    rw [initPC, beforeAt, BitVec.add_assoc]
    rfl
  have parts := loop_execution head 254 (by decide) loopPC index (begin.keeps_code code)
    (begin.keeps_code_rights rights) (begin.keeps_table exponentLoaded) aligned (entry_grants s r)
  obtain ⟨loop, atExit, loopGrants, frame⟩ := parts
  have bodyPath := begin.append loop
  have stack : current.reg 2#5 = s.reg 2#5 - 176#64 := frame.stack.trans (initSP.trans beforeSP)
  have output : current.reg 9#5 = s.reg 11#5 := frame.destination.trans (dst.trans (saved _ (by decide)))
  have writes := finish_effect current (output_separation s current r stack output)
  have copy := fragment_replay boundary_decodes.2.2.1 (code_position base _ current atExit) (bodyPath.keeps_code code)
    ((bodyPath.keeps_code_rights rights).permits .invert) (finish_data r bodyPath loopGrants stack output)
  have finishPC : ready.pc = base + 0x92#64 := by
    rw [show ready.pc = _ from writes.2.2.1, show current.pc = _ from atExit, BitVec.add_assoc]
    rfl
  have copied := bodyPath.append copy
  obtain ⟨saveAlign, saveRead, saveValues⟩ := ready_frame s current r frame stack output
  have ret := fragment_replay boundary_decodes.2.2.2 (code_position base _ ready finishPC) (copied.keeps_code code)
    ((copied.keeps_code_rights rights).permits .invert) (restore_grants ready saveAlign saveRead)
  obtain ⟨input, one⟩ := head_value s r
  have init : EthLib.Base.ByteOrder.ofLE (accumulator head).bytes =
      representativeRounds (EthLib.Base.ByteOrder.ofLE (inputWords s).bytes) 0 (exponent / 2^255) := one
  have value := loop_value head 254 (by decide) loopPC index (begin.keeps_code code) (begin.keeps_code_rights rights)
    (begin.keeps_table exponentLoaded) aligned (entry_grants s r) (entry_input_apart s r) input init
  have status := loop_status head 254 (by decide) loopPC index (begin.keeps_code code) (begin.keeps_code_rights rights)
    (begin.keeps_table exponentLoaded) aligned (entry_grants s r)
  exact ⟨boundary s, copied.append ret, returned_result s current r frame stack output value status alignedReturn, rfl⟩

end Crypto.X25519.Invert.RISCV64
