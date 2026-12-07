import Proofs.ARM64.ImportedInstructionLocality

namespace Crypto.ARM64.Imported

/-- Nested callers can grant additional access to their private bytes. A
subcall still sees the same architectural octets at all of its accesses. -/
def SameOctetsOn (footprint : BitVec 64 → Prop) (left right : Arm64.Memory) : Prop :=
  ∀ p, footprint p → left.read8 p = right.read8 p

def OctetsOnRange (left right : Arm64.Memory) (address : BitVec 64) (bytes : Nat) : Prop :=
  ∀ i, i < bytes → left.read8 (address + BitVec.ofNat 64 i) = right.read8 (address + BitVec.ofNat 64 i)

theorem sameOctets_write8 {footprint : BitVec 64 → Prop} {left right : Arm64.Memory}
    (same : SameOctetsOn footprint left right) (address : BitVec 64) (value : BitVec 8) :
    SameOctetsOn footprint (left.write8 address value) (right.write8 address value) := by
  intro p hp
  by_cases hit : p = address
  · subst p
    simp [Arm64.Memory.read8, Arm64.Memory.write8]
  · simpa [Arm64.Memory.read8, Arm64.Memory.write8, hit] using same p hp

theorem sameOctets_writeSized {footprint : BitVec 64 → Prop} {left right : Arm64.Memory}
    (same : SameOctetsOn footprint left right) (size : Arm64.MemWidth) (address : BitVec 64) (value : BitVec 64) :
    SameOctetsOn footprint (left.writeSized size address value) (right.writeSized size address value) := by
  cases size <;> simp only [Arm64.Memory.writeSized, Arm64.Memory.write64,
    Arm64.Memory.write32, Arm64.Memory.write16]
  all_goals repeat' apply sameOctets_write8
  all_goals exact same

theorem readSized_octets_eq (left right : Arm64.Memory) (address : BitVec 64) (size : Arm64.MemWidth)
    (signed : Bool) (byte : OctetsOnRange left right address size.bytes) :
    left.readSized size signed address = right.readSized size signed address := by
  cases size with
  | B8 =>
    have b0 := byte 0 (by decide)
    simp only [BitVec.add_zero] at b0
    simp only [Arm64.Memory.readSized]
    rw [b0]
  | H16 =>
    have b0 := byte 0 (by decide)
    have b1 := byte 1 (by decide)
    simp only [Arm64.Memory.readSized, Arm64.Memory.read16]
    rw [b0, b1]
  | W32 =>
    have b0 := byte 0 (by decide)
    have b1 := byte 1 (by decide)
    have b2 := byte 2 (by decide)
    have b3 := byte 3 (by decide)
    simp only [Arm64.Memory.readSized, Arm64.Memory.read32]
    rw [b0, b1, b2, b3]
  | X64 =>
    have b0 := byte 0 (by decide)
    have b1 := byte 1 (by decide)
    have b2 := byte 2 (by decide)
    have b3 := byte 3 (by decide)
    have b4 := byte 4 (by decide)
    have b5 := byte 5 (by decide)
    have b6 := byte 6 (by decide)
    have b7 := byte 7 (by decide)
    simp only [Arm64.Memory.readSized, Arm64.Memory.read64]
    rw [b0, b1, b2, b3, b4, b5, b6, b7]

theorem permission_ldr_setMem (width : Arm64.Width) (size : Arm64.MemWidth) (signed : Bool)
    (rt : Arm64.Reg) (addr : Arm64.AddrMode) (s : Arm64.State) (m : Arm64.Memory)
    (range : OctetsOnRange s.mem m (Arm64.evalAddrMode s addr).1 size.bytes)
    (guard : m.canRead (Arm64.evalAddrMode s addr).1 size.bytes =
      s.mem.canRead (Arm64.evalAddrMode s addr).1 size.bytes) :
    Arm64.execLdr width size signed rt addr (s.setMem m) =
      (Arm64.execLdr width size signed rt addr s).setMem m := by
  have value := (readSized_octets_eq s.mem m _ size signed range).symm
  simp only [Arm64.execLdr, locality_alignment_setMem, locality_address_setMem,
    locality_mem_setMem, guard, value]
  repeat' split
  all_goals simp only [locality_status_setMem, locality_writeReg64_setMem,
    locality_writeReg_setMem, locality_advance_setMem]

theorem permission_ldp_setMem (width : Arm64.Width) (signed : Bool) (rt1 rt2 : Arm64.Reg)
    (addr : Arm64.AddrMode) (s : Arm64.State) (m : Arm64.Memory)
    (first : OctetsOnRange s.mem m (Arm64.evalAddrMode s addr).1 (pairSize width signed).bytes)
    (second : OctetsOnRange s.mem m ((Arm64.evalAddrMode s addr).1 + pairStep width signed) (pairSize width signed).bytes)
    (guard1 : m.canRead (Arm64.evalAddrMode s addr).1 (pairSize width signed).bytes =
      s.mem.canRead (Arm64.evalAddrMode s addr).1 (pairSize width signed).bytes)
    (guard2 : m.canRead ((Arm64.evalAddrMode s addr).1 + pairStep width signed) (pairSize width signed).bytes =
      s.mem.canRead ((Arm64.evalAddrMode s addr).1 + pairStep width signed) (pairSize width signed).bytes) :
    Arm64.execLdp width signed rt1 rt2 addr (s.setMem m) =
      (Arm64.execLdp width signed rt1 rt2 addr s).setMem m := by
  cases width <;> cases signed
  all_goals dsimp only [pairSize, pairStep] at first second guard1 guard2
  case W32.false =>
    have value1 := (readSized_octets_eq s.mem m (Arm64.evalAddrMode s addr).1 .W32 false first).symm
    have value2 := (readSized_octets_eq s.mem m ((Arm64.evalAddrMode s addr).1 + 4#64) .W32 false second).symm
    simp only [Arm64.execLdp, locality_alignment_setMem, locality_address_setMem, locality_mem_setMem]
    try simp only [guard1, guard2, value1, value2]
    repeat' split
    all_goals simp_all [locality_status_setMem, locality_writeReg64_setMem,
      locality_writeReg_setMem, locality_advance_setMem, Arm64.MemWidth.bytes]
  case W32.true =>
    have value1 := (readSized_octets_eq s.mem m (Arm64.evalAddrMode s addr).1 .W32 true first).symm
    have value2 := (readSized_octets_eq s.mem m ((Arm64.evalAddrMode s addr).1 + 4#64) .W32 true second).symm
    simp only [Arm64.execLdp, locality_alignment_setMem, locality_address_setMem, locality_mem_setMem]
    try simp only [guard1, guard2, value1, value2]
    repeat' split
    all_goals simp_all [locality_status_setMem, locality_writeReg64_setMem,
      locality_writeReg_setMem, locality_advance_setMem, Arm64.MemWidth.bytes]
  case W64.false =>
    have value1 := (readSized_octets_eq s.mem m (Arm64.evalAddrMode s addr).1 .X64 false first).symm
    have value2 := (readSized_octets_eq s.mem m ((Arm64.evalAddrMode s addr).1 + 8#64) .X64 false second).symm
    simp only [Arm64.execLdp, locality_alignment_setMem, locality_address_setMem, locality_mem_setMem]
    try simp only [guard1, guard2, value1, value2]
    repeat' split
    all_goals simp_all [locality_status_setMem, locality_writeReg64_setMem,
      locality_writeReg_setMem, locality_advance_setMem, Arm64.MemWidth.bytes]
  case W64.true =>
    have value1 := (readSized_octets_eq s.mem m (Arm64.evalAddrMode s addr).1 .W32 true first).symm
    have value2 := (readSized_octets_eq s.mem m ((Arm64.evalAddrMode s addr).1 + 4#64) .W32 true second).symm
    simp only [Arm64.execLdp, locality_alignment_setMem, locality_address_setMem, locality_mem_setMem]
    try simp only [guard1, guard2, value1, value2]
    repeat' split
    all_goals simp_all [locality_status_setMem, locality_writeReg64_setMem,
      locality_writeReg_setMem, locality_advance_setMem, Arm64.MemWidth.bytes]

theorem permission_str (footprint : BitVec 64 → Prop) (size : Arm64.MemWidth)
    (rt : Arm64.Reg) (addr : Arm64.AddrMode) (s : Arm64.State) (m : Arm64.Memory)
    (same : SameOctetsOn footprint s.mem m)
    (guard : m.canWrite (Arm64.evalAddrMode s addr).1 size.bytes =
      s.mem.canWrite (Arm64.evalAddrMode s addr).1 size.bytes) :
    CPUState (Arm64.execStr size rt addr s) = CPUState (Arm64.execStr size rt addr (s.setMem m)) ∧
    SameOctetsOn footprint (Arm64.execStr size rt addr s).mem (Arm64.execStr size rt addr (s.setMem m)).mem := by
  constructor
  · simp only [Arm64.execStr, locality_alignment_setMem, locality_address_setMem,
      locality_mem_setMem, locality_read_setMem, guard]
    repeat' split
    all_goals simp only [locality_CPU_advance, locality_CPU_status,
      locality_CPU_writeReg64, locality_CPU_setMem]
  · simp only [Arm64.execStr, locality_alignment_setMem, locality_address_setMem,
      locality_mem_setMem, locality_read_setMem, guard]
    repeat' split
    all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
    all_goals first
      | exact same
      | exact @sameOctets_writeSized footprint s.mem m same size (Arm64.evalAddrMode s addr).1 (s.readReg64 rt)

theorem permission_stp (footprint : BitVec 64 → Prop) (width : Arm64.Width)
    (rt1 rt2 : Arm64.Reg) (addr : Arm64.AddrMode) (s : Arm64.State) (m : Arm64.Memory)
    (same : SameOctetsOn footprint s.mem m)
    (guard1 : m.canWrite (Arm64.evalAddrMode s addr).1 (pairSize width false).bytes =
      s.mem.canWrite (Arm64.evalAddrMode s addr).1 (pairSize width false).bytes)
    (guard2 : m.canWrite ((Arm64.evalAddrMode s addr).1 + pairStep width false) (pairSize width false).bytes =
      s.mem.canWrite ((Arm64.evalAddrMode s addr).1 + pairStep width false) (pairSize width false).bytes) :
    CPUState (Arm64.execStp width rt1 rt2 addr s) = CPUState (Arm64.execStp width rt1 rt2 addr (s.setMem m)) ∧
    SameOctetsOn footprint (Arm64.execStp width rt1 rt2 addr s).mem (Arm64.execStp width rt1 rt2 addr (s.setMem m)).mem := by
  cases width
  all_goals simp only [pairSize, pairStep, Bool.false_eq_true, if_false, Arm64.MemWidth.bytes] at guard1 guard2
  case W32 =>
    constructor
    · simp only [Arm64.execStp, locality_alignment_setMem, locality_address_setMem,
        locality_mem_setMem, locality_read_setMem]
      try simp only [guard1, guard2]
      repeat' split
      all_goals simp only [locality_CPU_advance, locality_CPU_status,
        locality_CPU_writeReg64, locality_CPU_setMem]
    · simp only [Arm64.execStp, locality_alignment_setMem, locality_address_setMem,
        locality_mem_setMem, locality_read_setMem]
      try simp only [guard1, guard2]
      repeat' split
      all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
      all_goals first
        | exact same
        | exact @sameOctets_writeSized footprint
            (s.mem.writeSized .W32 (Arm64.evalAddrMode s addr).1 (s.readReg64 rt1))
            (m.writeSized .W32 (Arm64.evalAddrMode s addr).1 (s.readReg64 rt1))
            (@sameOctets_writeSized footprint s.mem m same .W32 (Arm64.evalAddrMode s addr).1 (s.readReg64 rt1))
            .W32 ((Arm64.evalAddrMode s addr).1 + 4#64) (s.readReg64 rt2)
  case W64 =>
    constructor
    · simp only [Arm64.execStp, locality_alignment_setMem, locality_address_setMem,
        locality_mem_setMem, locality_read_setMem]
      try simp only [guard1, guard2]
      repeat' split
      all_goals simp only [locality_CPU_advance, locality_CPU_status,
        locality_CPU_writeReg64, locality_CPU_setMem]
    · simp only [Arm64.execStp, locality_alignment_setMem, locality_address_setMem,
        locality_mem_setMem, locality_read_setMem]
      try simp only [guard1, guard2]
      repeat' split
      all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
      all_goals first
        | exact same
        | exact @sameOctets_writeSized footprint
            (s.mem.writeSized .X64 (Arm64.evalAddrMode s addr).1 (s.readReg64 rt1))
            (m.writeSized .X64 (Arm64.evalAddrMode s addr).1 (s.readReg64 rt1))
            (@sameOctets_writeSized footprint s.mem m same .X64 (Arm64.evalAddrMode s addr).1 (s.readReg64 rt1))
            .X64 ((Arm64.evalAddrMode s addr).1 + 8#64) (s.readReg64 rt2)


theorem octets_of_readonly (footprint : BitVec 64 → Prop) (s : Arm64.State) (m : Arm64.Memory)
    (same : SameOctetsOn footprint s.mem m) (step : Arm64.State → Arm64.State)
    (commute : step (s.setMem m) = (step s).setMem m)
    (unchanged : (step s).mem = s.mem) :
    CPUState (step s) = CPUState (step (s.setMem m)) ∧
    SameOctetsOn footprint (step s).mem (step (s.setMem m)).mem := by
  have cpu := congrArg CPUState commute
  have erased : CPUState (step (s.setMem m)) = CPUState (step s) := by
    simpa only [locality_CPU_setMem] using cpu
  have memory := congrArg Arm64.State.mem commute
  change (step (s.setMem m)).mem = m at memory
  refine ⟨erased.symm, ?_⟩
  intro p hp
  rw [unchanged, memory]
  exact same p hp

theorem octets_memory_free (footprint : BitVec 64 → Prop) (instruction : Arm64.Instr)
    (free : memoryFreeInstruction instruction = true) (s : Arm64.State) (m : Arm64.Memory)
    (same : SameOctetsOn footprint s.mem m) :
    CPUState (Arm64.execInstWithSvc Arm64.noSyscalls instruction s) =
      CPUState (Arm64.execInstWithSvc Arm64.noSyscalls instruction (s.setMem m)) ∧
    SameOctetsOn footprint (Arm64.execInstWithSvc Arm64.noSyscalls instruction s).mem
      (Arm64.execInstWithSvc Arm64.noSyscalls instruction (s.setMem m)).mem := by
  have self := memory_free_setMem instruction free s s.mem
  have memory := congrArg Arm64.State.mem self
  have unchanged : (Arm64.execInstWithSvc Arm64.noSyscalls instruction s).mem = s.mem := by
    simpa only [locality_setMem_self, locality_mem_setMem] using memory
  exact octets_of_readonly footprint s m same (Arm64.execInstWithSvc Arm64.noSyscalls instruction)
    (memory_free_setMem instruction free s m) unchanged


private theorem octets_range (footprint : BitVec 64 → Prop) (left right : Arm64.Memory)
    (same : SameOctetsOn footprint left right) (a : DataAccess)
    (access : ∀ i < a.bytes, footprint (a.address + BitVec.ofNat 64 i)) :
    OctetsOnRange left right a.address a.bytes :=
  fun i fit => same _ (access i fit)

theorem permitted_permission_locality (footprint : BitVec 64 → Prop) (instruction : Arm64.Instr)
    (permitted : permittedInstruction instruction = true) (s : Arm64.State) (m : Arm64.Memory)
    (same : SameOctetsOn footprint s.mem m) (cover : ProtectedAccesses footprint instruction s)
    (serialAccess : ∀ a ∈ dataAccesses instruction s, a.Allowed s.mem)
    (actualAccess : ∀ a ∈ dataAccesses instruction s, a.Allowed m) :
    CPUState (Arm64.execInstWithSvc Arm64.noSyscalls instruction s) =
      CPUState (Arm64.execInstWithSvc Arm64.noSyscalls instruction (s.setMem m)) ∧
    SameOctetsOn footprint (Arm64.execInstWithSvc Arm64.noSyscalls instruction s).mem
      (Arm64.execInstWithSvc Arm64.noSyscalls instruction (s.setMem m)).mem := by
  let concrete := instruction
  cases instruction <;> simp only [permittedInstruction, Bool.false_eq_true] at permitted
  case ldr width size signed rt addr =>
    let a : DataAccess := ⟨false, (Arm64.evalAddrMode s addr).1, size.bytes⟩
    have member : a ∈ dataAccesses (.ldr width size signed rt addr) s := by simp [a, dataAccesses]
    have guard : m.canRead a.address a.bytes = s.mem.canRead a.address a.bytes :=
      (actualAccess a member).trans (serialAccess a member).symm
    exact octets_of_readonly footprint s m same (Arm64.execLdr width size signed rt addr)
      (permission_ldr_setMem width size signed rt addr s m
        (octets_range footprint s.mem m same a (cover a member)) guard)
      (locality_ldr_mem width size signed rt addr s)
  case ldp width signed rt1 rt2 addr =>
    let a : DataAccess := ⟨false, (Arm64.evalAddrMode s addr).1, (pairSize width signed).bytes⟩
    let b : DataAccess := ⟨false, (Arm64.evalAddrMode s addr).1 + pairStep width signed, (pairSize width signed).bytes⟩
    have ma := locality_ldp_first_member width signed rt1 rt2 addr s
    have mb := locality_ldp_second_member width signed rt1 rt2 addr s
    have ga : m.canRead a.address a.bytes = s.mem.canRead a.address a.bytes :=
      (actualAccess a ma).trans (serialAccess a ma).symm
    have gb : m.canRead b.address b.bytes = s.mem.canRead b.address b.bytes :=
      (actualAccess b mb).trans (serialAccess b mb).symm
    exact octets_of_readonly footprint s m same (Arm64.execLdp width signed rt1 rt2 addr)
      (permission_ldp_setMem width signed rt1 rt2 addr s m
        (octets_range footprint s.mem m same a (cover a ma))
        (octets_range footprint s.mem m same b (cover b mb)) ga gb)
      (locality_ldp_mem width signed rt1 rt2 addr s)
  case str size rt addr =>
    let a : DataAccess := ⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩
    have member : a ∈ dataAccesses (.str size rt addr) s := by simp [a, dataAccesses]
    have guard : m.canWrite a.address a.bytes = s.mem.canWrite a.address a.bytes :=
      (actualAccess a member).trans (serialAccess a member).symm
    exact permission_str footprint size rt addr s m same guard
  case stp width rt1 rt2 addr =>
    let a : DataAccess := ⟨true, (Arm64.evalAddrMode s addr).1, (pairSize width false).bytes⟩
    let b : DataAccess := ⟨true, (Arm64.evalAddrMode s addr).1 + pairStep width false, (pairSize width false).bytes⟩
    have ma := locality_stp_first_member width rt1 rt2 addr s
    have mb := locality_stp_second_member width rt1 rt2 addr s
    have ga : m.canWrite a.address a.bytes = s.mem.canWrite a.address a.bytes :=
      (actualAccess a ma).trans (serialAccess a ma).symm
    have gb : m.canWrite b.address b.bytes = s.mem.canWrite b.address b.bytes :=
      (actualAccess b mb).trans (serialAccess b mb).symm
    exact permission_stp footprint width rt1 rt2 addr s m same ga gb
  all_goals exact octets_memory_free footprint concrete (by rfl) s m same

theorem permitted_projected_permission_locality (footprint : BitVec 64 → Prop) (instruction : Arm64.Instr)
    (permitted : permittedInstruction instruction = true) (serial other : Arm64.State)
    (cpu : CPUProjection serial = CPUProjection other) (same : SameOctetsOn footprint serial.mem other.mem)
    (accessesProtected : ProtectedAccesses footprint instruction serial)
    (actualAccess : ∀ a ∈ dataAccesses instruction serial, a.Allowed other.mem)
    (running : (Arm64.execInstWithSvc Arm64.noSyscalls instruction serial).status = .Running) :
    CPUProjection (Arm64.execInstWithSvc Arm64.noSyscalls instruction serial) =
      CPUProjection (Arm64.execInstWithSvc Arm64.noSyscalls instruction other) ∧
    SameOctetsOn footprint (Arm64.execInstWithSvc Arm64.noSyscalls instruction serial).mem
      (Arm64.execInstWithSvc Arm64.noSyscalls instruction other).mem ∧
    (Arm64.execInstWithSvc Arm64.noSyscalls instruction other).status = .Running ∧
    GlobalTail (Arm64.execInstWithSvc Arm64.noSyscalls instruction serial) = GlobalTail serial ∧
    GlobalTail (Arm64.execInstWithSvc Arm64.noSyscalls instruction other) = GlobalTail other := by
  have state := locality_state_of_projection serial other cpu
  have core := permitted_permission_locality footprint instruction permitted serial other.mem same accessesProtected
    (permitted_accesses_allowed instruction serial permitted running) actualAccess
  have actual := congrArg (Arm64.execInstWithSvc Arm64.noSyscalls instruction) state
  have after : Arm64.execInstWithSvc Arm64.noSyscalls instruction other =
      CPUOverlay (Arm64.execInstWithSvc Arm64.noSyscalls instruction (serial.setMem other.mem)) other :=
    actual.trans (permitted_global_overlay instruction permitted (serial.setMem other.mem) other)
  have projectedCore := congrArg CPUProjection core.1
  have projected : CPUProjection (Arm64.execInstWithSvc Arm64.noSyscalls instruction serial) =
      CPUProjection (Arm64.execInstWithSvc Arm64.noSyscalls instruction (serial.setMem other.mem)) := by
    simpa only [locality_projection_CPUState] using projectedCore
  have projectedActual := congrArg CPUProjection after
  have projectOther : CPUProjection (Arm64.execInstWithSvc Arm64.noSyscalls instruction other) =
      CPUProjection (Arm64.execInstWithSvc Arm64.noSyscalls instruction (serial.setMem other.mem)) := by
    simpa only [locality_projection_overlay] using projectedActual
  have paired := projected.trans projectOther.symm
  have statuses := congrArg Arm64.State.status paired
  change (Arm64.execInstWithSvc Arm64.noSyscalls instruction serial).status =
    (Arm64.execInstWithSvc Arm64.noSyscalls instruction other).status at statuses
  refine ⟨paired, ?_, statuses.symm.trans running, permitted_global_tail instruction permitted serial,
    permitted_global_tail instruction permitted other⟩
  intro p hp
  exact (core.2 p hp).trans (congrArg (fun s : Arm64.State => s.mem.read8 p) after).symm

theorem noLazy_writeSized_point (m : Arm64.Memory) (size : Arm64.MemWidth)
    (a p value : BitVec 64) (clean : m.isLazyFree p = false) :
    (m.writeSized size a value).isLazyFree p = false := by
  cases size <;>
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write64, Arm64.Memory.write32, Arm64.Memory.write16,
      lazy_write8, clean]
  all_goals simp

theorem permitted_noLazy (i : Arm64.Instr) (allowed : permittedInstruction i = true)
    (s : Arm64.State) (p : BitVec 64) (clean : s.mem.isLazyFree p = false) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem.isLazyFree p = false := by
  let concrete := i
  cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
  case ldr width size signed rt addr => exact (congrArg (·.isLazyFree p) (locality_ldr_mem width size signed rt addr s)).trans clean
  case ldp width signed rt1 rt2 addr => exact (congrArg (·.isLazyFree p) (locality_ldp_mem width signed rt1 rt2 addr s)).trans clean
  case str size rt addr =>
    simp only [Arm64.execInstWithSvc, Arm64.execStr]
    repeat' split
    all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
    all_goals first | exact clean | exact noLazy_writeSized_point _ _ _ _ _ clean
  case stp width rt1 rt2 addr =>
    cases width <;> simp only [Arm64.execInstWithSvc, Arm64.execStp]
    all_goals repeat' split
    all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
    all_goals first | exact clean | exact noLazy_writeSized_point _ _ _ _ _ (noLazy_writeSized_point _ _ _ _ _ clean)
  all_goals have noMem := memory_free_setMem concrete (by rfl) s s.mem
  all_goals have cell := congrArg Arm64.State.mem noMem
  all_goals exact (by simpa only [locality_setMem_self, locality_mem_setMem] using cell :
    (Arm64.execInstWithSvc Arm64.noSyscalls concrete s).mem = s.mem) ▸ clean

end Crypto.ARM64.Imported
