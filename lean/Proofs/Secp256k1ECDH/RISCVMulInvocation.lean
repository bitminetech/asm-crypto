import Proofs.Secp256k1ECDH.RISCVPreparedMemory
import Proofs.Secp256k1ECDH.RISCVChildCall

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256 (stackRegion_aligned frame_base_end regionSlice regionSlice_inside regionSlice_valid
  regionSlices_disjoint disjoint_subsets)
open Crypto.Poly1305.RISCV64 (aligned_add align_link)

set_option maxRecDepth 17000
set_option maxHeartbeats 900000

theorem replay_read_slice {base : Addr} {s t : CPU} {events} (path : Replay (imagesAt base) s events t)
    {region : Region} (right : Readable s.mem region) (off n : Nat) (fits : off + n ≤ region.bytes) :
    Readable t.mem (regionSlice region off n) := by
  refine ⟨regionSlice_valid _ _ _ right.valid fits, ?_⟩
  intro p present
  have read := right.read p (regionSlice_inside _ _ _ right.valid fits p present)
  have allowed : (Access.read p .byte).permitted s.mem = true := by
    simpa only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using read
  simpa only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using
    path.keeps_access _ allowed

theorem replay_write_slice {base : Addr} {s t : CPU} {events} (path : Replay (imagesAt base) s events t)
    {region : Region} (right : Writable s.mem region) (off n : Nat) (fits : off + n ≤ region.bytes) :
    Writable t.mem (regionSlice region off n) := by
  refine ⟨regionSlice_valid _ _ _ right.valid fits, ?_⟩
  intro p present
  have write := right.write p (regionSlice_inside _ _ _ right.valid fits p present)
  have allowed : (Access.write p .byte).permitted s.mem = true := by
    simpa only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using write
  simpa only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using
    path.keeps_access _ allowed

theorem mul_path {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    Replay (imagesAt base) s (((prefixEvents s ++ observations gate (entered s)) ++
      observations setupMul (tested s)) ++ observations (mulArguments ++ [callMul]) (mulPrepared s)) (mulEntered s) :=
  (((entry_replay c).append (gate_replay c)).append (setup_replay c yes)).append (mul_call_replay c yes)

theorem mul_child_invocation {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    PointMul.RISCV64.Invocation (mulBase base) (mulEntered s) := by
  let child := mulEntered s
  have e := mul_entered c yes
  have path := mul_path c yes
  obtain ⟨fr, key, gen, dst⟩ := mulCallRegions c yes
  have table := scalar_table base
  have sp : child.reg 2#5 = s.reg 2#5 - 400#64 := e.stack.trans (prepared_stack c yes)
  have capacity : 400 ≤ (s.reg 2#5).toNat := Nat.le_trans (by decide : 400 ≤ 1392) c.stackAvailable
  have stack : (child.reg 2#5).toNat % 16 = 0 := by
    rw [sp]
    exact stackRegion_aligned _ 400 c.stackAligned (by decide) capacity
  have stack8 : (child.reg 2#5).toNat % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero stack))
  have publicBase : base.toNat % 2 = 0 := (c.executable .main).align
  have tableBase : (PointMul.RISCV64.tableAt (mulBase base)).base = (constants base).base := by
    rw [table]
    change (constants base).base + 0#64 = _
    rw [BitVec.add_zero]
  have held (p : Addr) (inside : (constants base).Contains p) :
      child.mem.cells p = s.mem.cells p := by
    change (mulEntered s).mem.cells p = _
    rw [e.memory]
    exact setup_table_same c yes p inside
  have tableLimbs (off : Nat) (fits : off + 32 ≤ 400) :
      Crypto.P256.ModAdd.RISCV64.readLimbs child.mem ((PointMul.RISCV64.tableAt (mulBase base)).base + BitVec.ofNat 64 off) =
      readLimbs s.mem ((constants base).base + BitVec.ofNat 64 off) := by
    rw [tableBase]
    exact read_limbs_on c.tableRead.valid held off fits
  have prime := tableLimbs 0 (by decide)
  change Crypto.P256.ModAdd.RISCV64.readLimbs child.mem ((PointMul.RISCV64.tableAt (mulBase base)).base + 0#64) =
    readLimbs s.mem ((constants base).base + 0#64) at prime
  rw [BitVec.add_zero, BitVec.add_zero] at prime
  have inverse := read_word_on c.tableRead.valid held 32 (by change 32 + 8 ≤ 400; decide)
  have frFit : 0 + 992 ≤ (frame s).bytes := by change 992 ≤ 1392; decide
  have keyFit : 992 + 32 ≤ (frame s).bytes := by change 1024 ≤ 1392; decide
  have genFit : 1024 + 96 ≤ (frame s).bytes := by change 1120 ≤ 1392; decide
  have dstFit : 1120 + 96 ≤ (frame s).bytes := by change 1216 ≤ 1392; decide
  have tabFit : 0 + 304 ≤ (constants base).bytes := by change 304 ≤ 400; decide
  refine
    { pc := e.pc
      separate := by rw [dst, gen]; exact fun p h => regionSlices_disjoint _ 1024 96 1120 96 c.memoryRead.valid (by decide) dstFit p h.symm
      separateScalar := by rw [dst, key]; exact fun p h => regionSlices_disjoint _ 992 32 1120 96 c.memoryRead.valid (by decide) dstFit p h.symm
      stackAvailable := ?_
      stackAligned := stack
      returnAligned := ?_
      inputRead := by rw [gen]; exact replay_read_slice path c.memoryRead 1024 96 genFit
      exponentRead := by rw [key]; exact replay_read_slice path c.memoryRead 992 32 keyFit
      outputWrite := by rw [dst]; exact replay_write_slice path c.memoryWrite 1120 96 dstFit
      stackRead := by rw [fr]; exact replay_read_slice path c.memoryRead 0 992 frFit
      stackWrite := by rw [fr]; exact replay_write_slice path c.memoryWrite 0 992 frFit
      table := by rw [table]; exact replay_read_slice path c.tableRead 0 304 tabFit
      inputAligned := ?_
      scalarAligned := ?_
      targetAligned := ?_
      tableAligned := by rw [tableBase]; exact c.tableAligned
      frameInput := ?_
      frameScalar := ?_
      frameOutput := ?_
      frameTable := ?_
      outputTable := ?_
      tablePrime := (congrArg Crypto.P256.ModAdd.Words.value prime).trans c.primeLiteral
      tableInverse := ?_
      tableCoefficient := (congrArg Crypto.P256.ModAdd.Words.value (tableLimbs 272 (by decide))).trans c.coefficientLiteral
      tableOne := ?_
      loaded := Loaded.restrict_mul (path.keeps_code c.loaded)
      codeExtent := fun i => c.codeExtent (.multiply i)
      executable := fun i => path.keeps_exec (c.executable (.multiply i))
      geometry := c.childGeometry }
  · have unwrapped := frame_base_end (s.reg 2#5) 400 capacity
    change (s.reg 2#5 - 400#64).toNat + 400 = (s.reg 2#5).toNat at unwrapped
    rw [sp]
    have := c.stackAvailable
    omega
  · rw [e.link]
    apply align_link
    rw [BitVec.toNat_add]
    change (base.toNat + 460) % 2 ^ 64 % 2 = 0
    omega
  · change ((mulEntered s).reg 10#5).toNat % 8 = 0
    rw [e.generator, ← e.stack]
    exact aligned_add _ _ stack8 (by decide)
  · change ((mulEntered s).reg 11#5).toNat % 8 = 0
    rw [e.scalar, ← e.stack]
    exact stack8
  · change ((mulEntered s).reg 12#5).toNat % 8 = 0
    rw [e.output, ← e.stack]
    exact aligned_add _ _ stack8 (by decide)
  · rw [fr, gen]; exact regionSlices_disjoint _ _ _ _ _ c.memoryRead.valid (by decide) genFit
  · rw [fr, key]; exact regionSlices_disjoint _ _ _ _ _ c.memoryRead.valid (by decide) keyFit
  · rw [fr, dst]; exact regionSlices_disjoint _ _ _ _ _ c.memoryRead.valid (by decide) dstFit
  · rw [fr, table]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.memoryRead.valid frFit)
      (regionSlice_inside _ _ _ c.tableRead.valid tabFit)
  · rw [dst, table]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.memoryRead.valid dstFit)
      (regionSlice_inside _ _ _ c.tableRead.valid tabFit)
  · rw [tableBase]
    exact (congrArg BitVec.toNat inverse).trans c.inverseLiteral
  · exact (congrArg Crypto.P256.ModAdd.Words.value (tableLimbs 40 (by decide))).trans c.unitLiteral

end Crypto.Secp256k1.ECDH.RISCV64
