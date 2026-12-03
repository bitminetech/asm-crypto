import Models.RISCV64SailMemoryProfile
import Models.RISCV64SailMemoryGeometry
import Models.RISCV64SailFetch
import Models.RISCV64SailDecodeProof

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

/-- System-register setup for scalar calls in the ordinary RAM window.
    The instruction semantics and device routing come from the pinned Sail model. -/
structure ScalarBoard (s : RegisterMachine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d
  privilege : s.regs.get? .cur_privilege = some .Machine
  status : s.regs.get? .mstatus = some 0
  security : s.regs.get? .mseccfg = some 0
  pmpConfig : s.regs.get? .pmpcfg_n = some (.replicate 64 0)
  pmpAddresses : s.regs.get? .pmpaddr_n = some (.replicate 64 0)
  htif : s.regs.get? .htif_tohost_base = some none
  pma : s.regs.get? .pma_regions = some [scalarRAMRegion]

theorem ScalarBoard.of_system {s next : RegisterMachine}
    (board : ScalarBoard s) (same : SystemRegistersAgree s next) : ScalarBoard next :=
  ⟨(same .misa (by decide)).trans board.misa,
   (same .cur_privilege (by decide)).trans board.privilege,
   (same .mstatus (by decide)).trans board.status,
   (same .mseccfg (by decide)).trans board.security,
   (same .pmpcfg_n (by decide)).trans board.pmpConfig,
   (same .pmpaddr_n (by decide)).trans board.pmpAddresses,
   (same .htif_tohost_base (by decide)).trans board.htif,
   (same .pma_regions (by decide)).trans board.pma⟩

theorem ScalarBoard.replaceRAM {s : RegisterMachine} (board : ScalarBoard s)
    (ram : Std.ExtHashMap Nat (BitVec 8)) : ScalarBoard { s with mem := ram } :=
  board.of_system (fun _ _ => rfl)

theorem ScalarBoard.decode {s : RegisterMachine} (board : ScalarBoard s) : DecodeProfile s :=
  ⟨board.misa, board.privilege, board.security⟩

theorem ScalarBoard.bare {s : RegisterMachine} (board : ScalarBoard s) : BareMachine s :=
  ⟨board.privilege, ⟨0, board.status, rfl⟩⟩

theorem ScalarBoard.compressed {s : RegisterMachine} (board : ScalarBoard s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s :=
  run_currentlyEnabled_zca s board.misa

/-- Initialization of the board's CSRs. Call setup supplies PC, GPRs and RAM. -/
def scalarBoardState : RegisterMachine :=
  { scalarRAMState with regs := scalarRAMState.regs.insert .misa 0x800000000014112d }

theorem scalarBoardState_board : ScalarBoard scalarBoardState := by
  constructor <;> simp [scalarBoardState, scalarRAMState, Std.ExtDHashMap.get?_insert]
  rfl

/-- The whole byte span lies in the board's ordinary RAM region. -/
def RAMWindow (a : Addr) (n : Nat) : Prop :=
  0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x100000000

theorem RAMWindow.noWrap {a : Addr} {n : Nat} (place : RAMWindow a n) :
    a.toNat + n ≤ 2 ^ 64 := by
  obtain ⟨_, h⟩ := place
  omega

theorem RAMWindow.prefix {a : Addr} {n k : Nat} (place : RAMWindow a n) (hk : k ≤ n) :
    RAMWindow a k := by
  exact ⟨place.1, by have h := place.2; omega⟩

theorem RAMWindow.offset {a : Addr} {n k size : Nat} (place : RAMWindow a n)
    (within : k + size ≤ n) (positive : 0 < size) :
    RAMWindow (a + BitVec.ofNat 64 k) size := by
  have window := place.2
  have toNat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + k < 2 ^ 64 by omega)]
  exact ⟨by rw [toNat]; exact Nat.le_trans place.1 (Nat.le_add_right _ _),
    by rw [toNat]; omega⟩

theorem RAMWindow.matched {a : Addr} {n : Nat} (place : RAMWindow a n) :
    matching_pma_region [scalarRAMRegion] (.Physaddr a) n = some scalarRAMRegion := by
  have lower := place.1
  have upper := place.2
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have endNat : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by omega)]
  have lowLe : (0x80000000#64) ≤ a := by simpa [BitVec.le_def] using lower
  have endLe : (0x80000000#64) ≤ a + BitVec.ofNat 64 n := by
    rw [BitVec.le_def, endNat]
    change 0x80000000 ≤ a.toNat + n
    omega
  have region : range_subset a (BitVec.ofNat 64 n) 0x80000000#64 0x80000000#64 = true := by
    have hLow := BitVec.toNat_sub_of_le lowLe
    have hEnd := BitVec.toNat_sub_of_le endLe
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, hLow, hEnd, endNat]
    omega
  have widthBits : Sail.get_slice_int 64 (n : Int) 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.get_slice_int, BitVec.extractLsb',
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 64 ∣ 2 ^ 65)
  simp [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr,
    zero_extend, Sail.BitVec.zeroExtend, to_bits, scalarRAMRegion, widthBits, region]

theorem scalarAligned_paddr (a : Addr) (n : Nat) (aligned : a.toNat % n = 0) :
    is_aligned_paddr (.Physaddr a) n = true := by
  simp [is_aligned_paddr, Sail.BitVec.toNatInt, ← Int.ofNat_tmod, aligned]

theorem ScalarBoard.physical {s : RegisterMachine} (board : ScalarBoard s)
    {a : Addr} {n : Nat} {access : MemoryAccessType mem_payload} (place : RAMWindow a n)
    (aligned : a.toNat % n = 0)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    PhysicalRAM s a n access := by
  refine ⟨place.noWrap, pma_aligned _ _ _ _ _ _ board.pma place.matched
    (scalarAligned_paddr a n aligned) ?_, pmp_disabled _ _ _ _ board.pmpConfig board.pmpAddresses⟩
  rcases scalar with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem ScalarBoard.ordinary {s : RegisterMachine} (board : ScalarBoard s)
    {a : Addr} {n : Nat} (place : RAMWindow a n) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have h := place.1
  exact ordinary_mmio s a n board.htif (by omega) (by omega)

theorem ScalarBoard.data {s : RegisterMachine} (board : ScalarBoard s)
    {a : Addr} {w : Width} (aligned : a.toNat % w.bytes = 0) : ScalarDataRAM s a w.bytes :=
  scalarDataRAM_of_aligned s a w board.security aligned

/-- The board fetch can read a four-byte granule even at a compressed
    instruction. The placement therefore includes four executable bytes. -/
def FetchPlacement (m : Memory) (pc : Addr) : Prop :=
  pc.toNat % 2 = 0 ∧ RAMWindow pc 4 ∧ m.canExec pc 4 = true

theorem ScalarBoard.fetchGrants {s : RegisterMachine} (board : ScalarBoard s)
    {m : Memory} {pc : Addr} (place : FetchPlacement m pc) : FetchGrants m s pc := by
  rcases place with ⟨even, area, executable⟩
  have halves :
      m.canExec pc 2 = true ∧ m.canExec (pc + 2#64) 2 = true := by
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true,
      Bool.and_eq_true, BitVec.add_assoc] at executable ⊢
    exact ⟨⟨executable.1, executable.2.1⟩, executable.2.2⟩
  have upperEven : (pc + 2#64).toNat % 2 = 0 := by
    have top := area.2
    rw [BitVec.toNat_add]
    change ((pc.toNat + 2) % 2 ^ 64) % 2 = 0
    have fits : pc.toNat + 2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt fits]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro aligned
    have hw : pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at aligned
      have h : ((pc.toNat % 4 : Nat) : Int) = 0 := (Int.ofNat_tmod pc.toNat 4).trans aligned
      omega
    exact ⟨board.physical area hw (Or.inr (Or.inr rfl)), (board.ordinary area).1, executable⟩
  · intro _
    have lower := area.prefix (k := 2) (by decide)
    exact ⟨board.physical lower even (Or.inr (Or.inr rfl)), (board.ordinary lower).1, halves.1⟩
  · intro _ _
    have upper : RAMWindow (pc + 2#64) 2 :=
      area.offset (k := 2) (size := 2) (by decide) (by decide)
    exact ⟨board.physical upper upperEven (Or.inr (Or.inr rfl)), (board.ordinary upper).1, halves.2⟩

theorem halfwordAddress (a : Addr) (aligned : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have bitZero := Nat.mod_two_eq_zero_iff_testBit_zero.mp aligned
  unfold Sail.BitVec.access
  rw [getElem!_pos a 0 (by decide)]
  simp [BitVec.getElem_eq_testBit_toNat, bitZero]

theorem ScalarBoard.fetch {s : RegisterMachine} (board : ScalarBoard s)
    {m : Memory} {pc : Addr} (programCounter : s.regs.get? .PC = some pc)
    (agree : RAMAgrees m s) (place : FetchPlacement m pc) :
    (LeanRV64D.Functions.fetch ()).run s = .ok (instructionBits m pc) s :=
  fetch_RAM s m pc programCounter (halfwordAddress pc place.1)
    board.compressed board.bare agree (board.fetchGrants place)

/-- The precise initial RAM footprint of a successful fetch. A compressed
    instruction uses two bytes only at a halfword boundary that is not a word
    boundary. A word-aligned fetch always reads four bytes in this profile. -/
def fetchFootprint (m : Memory) (pc : Addr) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !(isRVC (m.read16 pc)) then 4 else 2

def ExactFetchPlacement (m : Memory) (pc : Addr) : Prop :=
  pc.toNat % 2 = 0 ∧ RAMWindow pc (fetchFootprint m pc) ∧
    m.canExec pc (fetchFootprint m pc) = true

theorem ScalarBoard.exactFetchGrants {s : RegisterMachine} (board : ScalarBoard s)
    {m : Memory} {pc : Addr} (place : ExactFetchPlacement m pc) : FetchGrants m s pc := by
  rcases place with ⟨even, area, executable⟩
  cases word : is_aligned_vaddr (.Virtaddr pc) 4
  · cases short : isRVC (m.read16 pc)
    · simp only [fetchFootprint, word, short, Bool.not_false, Bool.false_or, if_true] at area executable
      exact board.fetchGrants ⟨even, area, executable⟩
    · simp only [fetchFootprint, word, short, Bool.not_true, Bool.false_or, Bool.false_eq_true,
        if_false] at area executable
      refine ⟨?_, fun _ => ⟨board.physical area even (Or.inr (Or.inr rfl)),
        (board.ordinary area).1, executable⟩, ?_⟩
      · intro aligned
        rw [word] at aligned
        contradiction
      · intro _ long
        rw [short] at long
        contradiction
  · simp only [fetchFootprint, word, Bool.true_or, if_true] at area executable
    exact board.fetchGrants ⟨even, area, executable⟩

theorem ScalarBoard.fetch_exact {s : RegisterMachine} (board : ScalarBoard s)
    {m : Memory} {pc : Addr} (programCounter : s.regs.get? .PC = some pc)
    (agree : RAMAgrees m s) (place : ExactFetchPlacement m pc) :
    (LeanRV64D.Functions.fetch ()).run s = .ok (instructionBits m pc) s :=
  fetch_RAM s m pc programCounter (halfwordAddress pc place.1)
    board.compressed board.bare agree (board.exactFetchGrants place)

#print axioms scalarBoardState_board
#print axioms ScalarBoard.of_system
#print axioms ScalarBoard.physical
#print axioms ScalarBoard.fetchGrants
#print axioms ScalarBoard.fetch
#print axioms ScalarBoard.fetch_exact

end Crypto.RISCV64.SailPort
