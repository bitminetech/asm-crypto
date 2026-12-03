import LeanRV64D.PhysMemInterface
import Models.RISCV64SHA256

namespace Crypto.RISCV64.SailPort

open LeanRV64D
open Sail.ConcurrencyInterfaceV1

private abbrev RAMState := SequentialState RegisterType trivialChoiceSource

/-- At each mapped byte, the local memory and Sail's physical RAM agree. The
    local permission metadata is checked separately from the physical bytes. -/
def RAMAgrees (m : Memory) (s : RAMState) : Prop :=
  ∀ a : Addr, (m.perm a).isSome = true →
    s.mem.get? a.toNat = some (m.read8 a)

private theorem toNat_succ (a : Addr) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem mapped_head_tail (m : Memory) (a : Addr) (n : Nat)
    (h : m.allPerm (·.isSome) a (n + 1) = true) :
    (m.perm a).isSome = true ∧ m.allPerm (·.isSome) (a + 1#64) n = true := by
  simpa [Arm64.Memory.allPerm] using h

def readValue (m : Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | 1 => m.read8 a
  | n + 2 => (readValue m (a + 1#64) (n + 1)).append (m.read8 a)

private theorem readByte_run (m : Memory) (s : RAMState) (a : Addr)
    (agree : RAMAgrees m s) (mapped : (m.perm a).isSome = true) :
    (PreSail.readByte (ue := exception) a.toNat).run s = .ok (m.read8 a) s := by
  have lookup := agree a mapped
  change s.mem[a.toNat]? = some (m.read8 a) at lookup
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, lookup]

theorem readBytes_ram (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (agree : RAMAgrees m s) (within : a.toNat + n ≤ 2 ^ 64)
    (mapped : m.allPerm (·.isSome) a n = true) :
    (PreSail.readBytes (ue := exception) n a.toNat).run s =
      .ok (readValue m a n, none) s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have mapped' := mapped_head_tail m a n mapped
    have atBase := readByte_run m s a agree mapped'.1
    change PreSail.readByte _ s = _ at atBase
    cases n with
    | zero =>
      rw [PreSail.readBytes]
      simp [EStateM.run, bind, EStateM.bind, atBase, pure, EStateM.pure, readValue]
    | succ n =>
      have next := toNat_succ a (by omega)
      have rest := ih (a + 1#64) (by omega) mapped'.2
      rw [next] at rest
      change PreSail.readBytes _ _ s = _ at rest
      rw [PreSail.readBytes]
      · simp only [EStateM.run, bind, EStateM.bind, atBase, rest]
        rfl
      · omega

private def putByte (s : RAMState) (address : Nat) (value : BitVec 8) : RAMState :=
  { s with mem := s.mem.insert address value }

private theorem writeByte_agrees (m : Memory) (s : RAMState) (a : Addr) (v : BitVec 8)
    (agree : RAMAgrees m s) : RAMAgrees (m.write8 a v) (putByte s a.toNat v) := by
  intro q mapped
  by_cases same : q = a
  · subst q
    simp [putByte, Arm64.Memory.write8, Arm64.Memory.read8]
  · have diff : q.toNat ≠ a.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have diff' : a.toNat ≠ q.toNat := Ne.symm diff
    simpa [putByte, Std.ExtHashMap.getElem?_insert, diff, diff', Arm64.Memory.write8,
      Arm64.Memory.read8, same] using agree q (by
        simpa [Arm64.Memory.write8, Arm64.Memory.perm, same] using mapped)

def writeByteList (m : Memory) (bytes : List (Nat × BitVec 8)) : Memory :=
  bytes.foldl (fun m (a, v) => m.write8 (BitVec.ofNat 64 a) v) m

def putByteList (s : RAMState) (bytes : List (Nat × BitVec 8)) : RAMState :=
  bytes.foldl (fun s (a, v) => putByte s a v) s

private theorem writeByteList_agrees (bytes : List (Nat × BitVec 8)) (m : Memory) (s : RAMState)
    (agree : RAMAgrees m s) (within : ∀ p ∈ bytes, p.1 < 2 ^ 64) :
    RAMAgrees (writeByteList m bytes) (putByteList s bytes) := by
  induction bytes generalizing m s with
  | nil => exact agree
  | cons p bytes ih =>
    rcases p with ⟨a, v⟩
    have bound := within (a, v) List.mem_cons_self
    have step := writeByte_agrees m s (BitVec.ofNat 64 a) v agree
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at step
    exact ih _ _ step (fun p hp => within p (List.mem_cons_of_mem _ hp))

private theorem forM_writeByte (bytes : List (Nat × BitVec 8)) (s : RAMState) :
    (bytes.forM (fun (a, v) => PreSail.writeByte (ue := exception) a v)).run s =
      .ok PUnit.unit (putByteList s bytes) := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih =>
    rcases p with ⟨a, v⟩
    exact ih (putByte s a v)

/-- Bytes of a scalar value, ordered from the least significant byte. -/
def storeBytes (a : Addr) {n : Nat} (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (a.toNat + i.val, v.extractLsb' (8 * i.val) 8))

theorem writeBytes_ram (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (PreSail.writeBytes (ue := exception) a.toNat v).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have h := forM_writeByte (storeBytes a v) s
  change ((storeBytes a v).forM (fun (a, v) => PreSail.writeByte a v) >>= fun _ =>
      pure true).run s = _
  simp only [EStateM.run, bind, EStateM.bind] at h ⊢
  rw [h]
  rfl

theorem storeBytes_agrees (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (v : BitVec (8 * n)) (agree : RAMAgrees m s) (within : a.toNat + n ≤ 2 ^ 64) :
    RAMAgrees (writeByteList m (storeBytes a v)) (putByteList s (storeBytes a v)) := by
  apply writeByteList_agrees _ m s agree
  intro p hp
  rw [storeBytes, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  have hi := i.isLt
  dsimp
  omega

@[simp] theorem putByteList_regs (s : RAMState) (bytes : List (Nat × BitVec 8)) :
    (putByteList s bytes).regs = s.regs := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => exact ih (putByte s p.1 p.2)

theorem readValue_one (m : Memory) (a : Addr) :
    readValue m a 1 = m.read8 a := rfl

theorem readValue_two (m : Memory) (a : Addr) :
    readValue m a 2 = m.read16 a := by
  simp [readValue, Arm64.Memory.read16]

theorem readValue_four (m : Memory) (a : Addr) :
    readValue m a 4 = m.read32 a := by
  simp [readValue, Arm64.Memory.read32, BitVec.add_assoc]

theorem readValue_eight (m : Memory) (a : Addr) :
    readValue m a 8 = m.read64 a := by
  simp [readValue, Arm64.Memory.read64, BitVec.add_assoc]

theorem read_ram_plain (m : Memory) (s : RAMState) (a : Addr) (n : Nat)
    (agree : RAMAgrees m s) (within : a.toNat + n ≤ 2 ^ 64)
    (mapped : m.allPerm (·.isSome) a n = true) :
    (Functions.read_ram .Read_plain (.Physaddr a) n false).run s =
      .ok (readValue m a n, ()) s := by
  have read := readBytes_ram m s a n agree within mapped
  simp only [EStateM.run] at read
  simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, Functions.default_meta]

theorem write_ram_plain (s : RAMState) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (Functions.write_ram .Write_plain (.Physaddr a) n v ()).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have write := writeBytes_ram s a n v
  simp only [EStateM.run] at write
  simp [Functions.write_ram, PreSail.sail_mem_write, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, write]

private theorem allPerm_mapped (m : Memory) (a : Addr) (n : Nat)
    (p : Option Arm64.Perm → Bool) (noneDenied : p none = false)
    (allowed : m.allPerm p a n = true) :
    m.allPerm (·.isSome) a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at allowed ⊢
    refine ⟨?_, ih _ allowed.2⟩
    cases h : m.perm a with
    | none => simp [h, noneDenied] at allowed
    | some p => rfl

theorem mapped_of_read (m : Memory) (a : Addr) (n : Nat)
    (allowed : m.canRead a n = true) : m.allPerm (·.isSome) a n = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at allowed
  exact allPerm_mapped m a n (·.r) rfl allowed.1

theorem mapped_of_exec (m : Memory) (a : Addr) (n : Nat)
    (allowed : m.canExec a n = true) : m.allPerm (·.isSome) a n = true :=
  allPerm_mapped m a n (·.x) rfl allowed

private theorem addressOfNat_add (a : Addr) (i : Nat) :
    BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
  simp [BitVec.ofNat_add]

theorem writeByteList_store_one (m : Memory) (a : Addr) (v : BitVec 8) :
    writeByteList m (storeBytes (n := 1) a v) = m.write8 a v := by
  simp [writeByteList, storeBytes, List.ofFn_succ]

theorem writeByteList_store_four (m : Memory) (a : Addr) (v : BitVec 32) :
    writeByteList m (storeBytes (n := 4) a v) = m.write32 a v := by
  simp [writeByteList, storeBytes, List.ofFn_succ, addressOfNat_add, Arm64.Memory.write32]

theorem writeByteList_store_eight (m : Memory) (a : Addr) (v : BitVec 64) :
    writeByteList m (storeBytes (n := 8) a v) = m.write64 a v := by
  simp [writeByteList, storeBytes, List.ofFn_succ, addressOfNat_add, Arm64.Memory.write64]

#print axioms read_ram_plain
#print axioms write_ram_plain
#print axioms storeBytes_agrees

end Crypto.RISCV64.SailPort
