import Proofs.BlsFpSignBit.RISCVStandardFinish

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset canRead_write64)
open Crypto.RISCV64 (CPU Addr Access Reg Width)
open Crypto.Poly1305.RISCV64 (Op execute DataGrants dataGrants_append)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (frameBase reserve reserve_stack saveStores saved phase_grants permitted_after
  prologue_split reserve_effect restoreLoads epilogue)
open Crypto.Kzg.FrCanonical.RISCV64 (read_window write_window)

def transfer : List Op := beforeCall ++ [call]

theorem Invocation.transfer_effect {base : Addr} (c : Invocation base) : execute transfer c.cpu = called c.cpu := by
  rw [transfer, execute_append, entry_effect]
  rfl

def localRegion (s : CPU) : Region := ⟨frameBase s, 160⟩

theorem Invocation.local_region {base : Addr} (c : Invocation base) :
    (localRegion c.cpu).Valid ∧ ∀ p, (localRegion c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  have room := c.stackRoom
  have limit := (c.cpu.reg 2#5).isLt
  constructor
  · change (frameBase c.cpu).toNat + 160 ≤ 2 ^ 64
    rw [c.frame_address]
    omega
  · intro p h
    change (frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 160 at h
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 400
    rw [c.frame_address] at h
    rw [c.bottom_address]
    omega

private theorem frame_aligned {base : Addr} (c : Invocation base) : (frameBase c.cpu).toNat % 8 = 0 := by
  rw [c.frame_address]
  have room := c.stackRoom
  have same := c.stackAlign
  omega

theorem Invocation.before_grants {base : Addr} (c : Invocation base) : DataGrants transfer c.cpu := by
  have windows : SizedWindows 160 [] [2#5] (reserve c.cpu) := by
    constructor
    · simp
    · intro r member off aligned fits
      obtain rfl := List.mem_singleton.mp member
      rw [reserve_stack]
      exact write_window c.cpu (localRegion c.cpu) c.local_region.1 (frame_aligned c)
        (fun p h => c.writeStack p (c.local_region.2 p h)) off aligned fits
  have frame := phase_grants (ops := saveStores saved.zipIdx) windows (by decide +kernel)
  have code : transfer = [scalar (.addi 2 2 (-160#64)) 2] ++
      (saveStores saved.zipIdx ++ (prepare ++ [call])) := by
    change (Crypto.BlsFpCanonical.RISCV64.StandardCall.prologue ++ prepare) ++ [call] = _
    rw [prologue_split]
    simp only [List.append_assoc]
  rw [code, dataGrants_append]
  refine ⟨⟨rfl, trivial⟩, ?_⟩
  change DataGrants (saveStores saved.zipIdx ++ (prepare ++ [call]))
    ((scalar (.addi 2 2 (-160#64)) 2).step c.cpu)
  rw [reserve_effect, dataGrants_append]
  exact ⟨frame, ⟨rfl, rfl, rfl, trivial⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem Invocation.canonical_permitted {base : Addr} (c : Invocation base) (access : Access)
    (initial : access.permitted c.cpu.mem = true) : access.permitted (childFinish c).mem = true := by
  have entry : access.permitted (called c.cpu).mem = true := c.transfer_effect ▸ permitted_after transfer c.cpu access initial
  have before : access.permitted (Crypto.BlsFpCanonical.RISCV64.StandardCall.called c.child.cpu).mem = true :=
    Crypto.BlsFpCanonical.RISCV64.StandardCall.transfer_effect c.child ▸
      permitted_after Crypto.BlsFpCanonical.RISCV64.StandardCall.transfer c.child.cpu access entry
  have after : access.permitted (Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplied c.child.cpu).mem = true :=
    permitted_after Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode _ access before
  exact permitted_after Crypto.BlsFpCanonical.RISCV64.StandardCall.afterCall
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplied c.child.cpu) access after

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem Invocation.after_grants {base : Addr} (c : Invocation base) {w : Crypto.BlsFpNeg.Words}
    (product : Product c w) (result : ChildResult c) : DataGrants afterCall (childFinish c) := by
  obtain ⟨ip, sourceStack, destinationOutput⟩ := c.child_return result
  let start := childFinish c
  let withPool := loaded start
  let differenceState := execute difference withPool
  let comparison := compared differenceState
  have loads := loads_effect start
  have sub := difference_effect withPool loads.clear
  have cmp := compare_after_clear differenceState
  have parentRead (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 160) :=
    read_window c.cpu (localRegion c.cpu) c.local_region.1 (frame_aligned c)
      (fun p h => c.readStack p (c.local_region.2 p h)) off aligned fits
  have readStack : SizedWindows 160 [2#5] [] start := by
    constructor
    · intro r seen off aligned fits
      obtain rfl := List.mem_singleton.mp seen
      rw [show start.reg 2#5 = (localRegion c.cpu).base from sourceStack]
      exact c.canonical_permitted _ (parentRead off aligned fits)
    · simp
  have loadRun : DataGrants loadStage start := phase_grants readStack (by decide +kernel)
  have ptr : withPool.reg 29#5 = (constantsRegion base).base := by
    rw [loads.pointer, modulusPointer, ip, continueAt, pool_location, BitVec.add_assoc]
    rfl
  have readTable : SizedWindows 56 [29#5] [] withPool := by
    constructor
    · intro r seen off aligned fits
      obtain rfl := List.mem_singleton.mp seen
      rw [ptr]
      exact permitted_after loadStage start _ (c.canonical_permitted _
        (read_window c.cpu _ c.constantsValid c.constantsAlign c.readConstants off aligned fits))
    · simp
  have subtractRun : DataGrants difference withPool := phase_grants readTable (by decide +kernel)
  have noMemory : SizedWindows 0 [] [] differenceState := by
    constructor <;> simp
  have compareRun : DataGrants (clearBorrow :: compare) differenceState :=
    phase_grants noMemory (by decide +kernel)
  have out : comparison.reg 9#5 = (outputRegion c.cpu).base :=
    cmp.2.2.2.2.trans (sub.2.2.2.2.2.2.trans (loads.output.trans destinationOutput))
  have memory : comparison.mem = start.mem := cmp.2.1.trans (sub.2.2.1.trans loads.memory)
  have outWindow : SizedWindows 8 [] [9#5] comparison := by
    constructor
    · simp
    · intro r seen off aligned fits
      obtain rfl := List.mem_singleton.mp seen
      rw [out, memory]
      exact c.canonical_permitted _
        (write_window c.cpu _ c.outputValid c.outputAlign c.writeOutput off aligned fits)
  have stored : DataGrants [emit] comparison := phase_grants outWindow (by decide +kernel)
  have split : body = loadStage ++ (difference ++ ((clearBorrow :: compare) ++ [emit])) := by
    simp only [body, loadStage, List.append_assoc, List.nil_append, List.cons_append]
  have last : DataGrants ((clearBorrow :: compare) ++ [emit]) differenceState :=
    (dataGrants_append (clearBorrow :: compare) [emit] differenceState).mpr
      ⟨compareRun, (compare_stage_state differenceState).symm ▸ stored⟩
  have rest : DataGrants (difference ++ ((clearBorrow :: compare) ++ [emit])) withPool :=
    (dataGrants_append difference ((clearBorrow :: compare) ++ [emit]) withPool).mpr ⟨subtractRun, last⟩
  have bodyRun : DataGrants body start := split.symm ▸
    (dataGrants_append loadStage (difference ++ ((clearBorrow :: compare) ++ [emit])) start).mpr
      ⟨loadRun, (load_stage_state start).symm ▸ rest⟩
  let mid := signed start
  have facts := c.sign_facts product result
  have restore : SizedWindows 160 [2#5] [] mid := by
    constructor
    · intro r seen off aligned fits
      obtain rfl := List.mem_singleton.mp seen
      have sp : mid.reg 2#5 = frameBase c.cpu := facts.stack.trans sourceStack
      rw [sp, show mid.mem = _ from facts.memory]
      have granted := c.canonical_permitted _ (parentRead off aligned fits)
      simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq] at granted ⊢
      exact ⟨granted.1, canRead_write64 _ _ _ _ _ granted.2⟩
    · simp
  unfold afterCall
  rw [List.append_assoc, dataGrants_append]
  refine ⟨bodyRun, ?_⟩
  change DataGrants ([scalar (.addi 10 0 0) 2] ++
    (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 160) 2, scalar .ret 2])) mid
  rw [dataGrants_append]
  refine ⟨⟨rfl, trivial⟩, ?_⟩
  rw [mark_effect]
  change DataGrants (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 160) 2, scalar .ret 2]) (mark mid)
  rw [dataGrants_append]
  have restoreMarked : SizedWindows 160 [2#5] [] (mark mid) := by
    rcases restore with ⟨rd, wr⟩
    constructor
    · intro r member off aligned fits
      obtain rfl := List.mem_singleton.mp member
      simpa only [mark_stack, mark_memory] using rd 2#5 (by simp) off aligned fits
    · simp
  exact ⟨phase_grants restoreMarked (by decide +kernel), ⟨rfl, rfl, trivial⟩⟩

end Crypto.BlsFpSignBit.RISCV64.StandardCall
