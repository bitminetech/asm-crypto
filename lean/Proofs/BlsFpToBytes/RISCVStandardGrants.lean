import Proofs.BlsFpToBytes.RISCVStandardFinish

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.BlsFpToBytes.Standard
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write)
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
  exact ⟨frame, ⟨rfl, rfl, rfl, rfl, trivial⟩⟩

private structure EncodeGrants (s : CPU) : Prop where
  read : ∀ i < 6, (Access.read (source s i) .double).permitted s.mem = true
  write : ∀ off < 48, (Access.write (s.reg 9#5 + BitVec.ofNat 64 off) .byte).permitted s.mem = true

set_option maxRecDepth 12000 in
private theorem bytes_grants (s : CPU) (base n : Nat) (fit : base + n ≤ 48)
    (write : ∀ off < 48, (Access.write (s.reg 9#5 + BitVec.ofNat 64 off) .byte).permitted s.mem = true) :
    DataGrants ((List.range n).flatMap (encodeByte base)) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let earlier := (List.range n).flatMap (encodeByte base)
    let prev := execute earlier s
    have allRegs (k : Nat) : (execute ((List.range k).flatMap (encodeByte base)) s).reg 9#5 = s.reg 9#5 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, execute_append]
        exact ((store_byte _ base k).2.2 9 (by decide)).trans ih
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dataGrants_append]
    refine ⟨ih (by omega), ?_⟩
    change DataGrants (encodeByte base n) prev
    let shift := scalar (.srli 6 5 (BitVec.ofNat 6 (8 * (7 - n)))) 4
    let next := shift.step prev
    have ptr : next.reg 9#5 = s.reg 9#5 := by
      have keep : next.reg 9#5 = prev.reg 9#5 := by
        change ((prev.advance 4).put 6#5 _).reg 9#5 = _
        simp [Crypto.RISCV64.reg_put]
      exact keep.trans (allRegs n)
    have perm : (Access.write (next.reg 9#5 + BitVec.ofNat 64 (base + n)) .byte).permitted next.mem = true := by
      rw [ptr]
      exact permitted_after [shift] prev _ (permitted_after earlier s _ (write (base + n) (by omega)))
    change true = true ∧ ((Access.write (next.reg 9#5 + BitVec.ofNat 64 (base + n)) .byte).permitted next.mem && true) = true ∧ True
    exact ⟨rfl, by rw [perm]; rfl, trivial⟩

private theorem limb_grants (s : CPU) (grants : EncodeGrants s) (i : Nat) (inside : i < 6) :
    DataGrants (encodeLimb i) s := by
  let op := scalar (.load .double 5 2 (BitVec.ofNat 64 (8 * i))) 2
  let next := op.step s
  have sp : next.reg 9#5 = s.reg 9#5 := by
    change ((s.advance 2).put 5#5 _).reg 9#5 = _
    simp [Crypto.RISCV64.reg_put]
  have nextGrants (off : Nat) (fits : off < 48) :
      (Access.write (next.reg 9#5 + BitVec.ofNat 64 off) .byte).permitted next.mem = true := by
    rw [sp]
    exact permitted_after [op] s _ (grants.write off fits)
  have reads := grants.read i inside
  change ((Access.read (source s i) .double).permitted s.mem && true) = true ∧ _
  exact ⟨by rw [reads]; rfl, bytes_grants next (destination i) 8 (by unfold destination; omega) nextGrants⟩

private theorem encoding_grants (indices : List Nat) (bounded : ∀ i ∈ indices, i < 6) (s : CPU)
    (grants : EncodeGrants s) : DataGrants (indices.flatMap encodeLimb) s := by
  induction indices generalizing s with
  | nil => trivial
  | cons i rest ih =>
    let next := execute (encodeLimb i) s
    have effects := (limb_effect s i).2.2
    have nextGrants : EncodeGrants next := by
      constructor
      · intro j fits
        rw [source, effects 2#5 (by decide) (by decide)]
        exact permitted_after (encodeLimb i) s _ (grants.read j fits)
      · intro off fits
        rw [effects 9#5 (by decide) (by decide)]
        exact permitted_after (encodeLimb i) s _ (grants.write off fits)
    rw [List.flatMap_cons, dataGrants_append]
    exact ⟨limb_grants s grants i (bounded i List.mem_cons_self),
      ih (fun j present => bounded j (List.mem_cons_of_mem _ present)) next nextGrants⟩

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
set_option maxHeartbeats 4000000 in
theorem Invocation.after_grants {base : Addr} (c : Invocation base) (result : ChildResult c) :
    DataGrants afterCall (childFinish c) := by
  obtain ⟨_, sourceStack, destinationOutput⟩ := c.child_return result
  have writeByte (off : Nat) (fits : off < 48) :
      (Access.write ((outputRegion c.cpu).base + BitVec.ofNat 64 off) .byte).permitted c.cpu.mem = true := by
    simp only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
    exact caller_region_write _ _ c.outputValid c.writeOutput _ 1 (by change off + 1 ≤ 48; omega)
  have parentRead (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 160) :=
    read_window c.cpu (localRegion c.cpu) c.local_region.1 (frame_aligned c)
      (fun p h => c.readStack p (c.local_region.2 p h)) off aligned fits
  have rights : EncodeGrants (childFinish c) := by
    constructor
    · intro i fits
      rw [source, sourceStack]
      exact c.canonical_permitted _ (parentRead (8 * i) (by omega) (by omega))
    · intro off fits
      rw [destinationOutput]
      exact c.canonical_permitted _ (writeByte off fits)
  have earlier : DataGrants encodeCode (childFinish c) :=
    encoding_grants (List.range 6) (fun _ h => List.mem_range.mp h) _ rights
  let mid := encoded (childFinish c)
  have r := encoding_facts _ (c.encoding_input result)
  have windows : SizedWindows 160 [2#5] [] mid := by
    constructor
    · intro r0 present off aligned fits
      obtain rfl := List.mem_singleton.mp present
      have sp : mid.reg 2#5 = frameBase c.cpu := (r.regs 2 (by decide) (by decide)).trans sourceStack
      rw [sp]
      exact permitted_after encodeCode _ _ (c.canonical_permitted _ (parentRead off aligned fits))
    · simp
  unfold afterCall
  rw [dataGrants_append]
  refine ⟨earlier, ?_⟩
  change DataGrants epilogue mid
  change DataGrants (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 160) 2, scalar .ret 2]) mid
  rw [dataGrants_append]
  exact ⟨phase_grants windows (by decide +kernel), ⟨rfl, rfl, trivial⟩⟩

end Crypto.BlsFpToBytes.RISCV64.StandardCall
