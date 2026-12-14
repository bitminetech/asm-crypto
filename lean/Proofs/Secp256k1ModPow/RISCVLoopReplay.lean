import Proofs.Secp256k1ModPow.RISCVCopyAccess
import Proofs.Secp256k1ModPow.RISCVCycle
import Proofs.Secp256k1ModPow.RISCVSail

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.P256.ModMul.RISCV64 (CallGrants)

abbrev ReadWindow (s : CPU) (base : Addr) (size : Nat) :=
  ∀ off : Nat, off % 8 = 0 → off + 8 ≤ size →
    (Access.read (base + BitVec.ofNat 64 off) .double).permitted s.mem = true

abbrev WriteWindow (s : CPU) (base : Addr) (size : Nat) :=
  ∀ off : Nat, off % 8 = 0 → off + 8 ≤ size →
    (Access.write (base + BitVec.ofNat 64 off) .double).permitted s.mem = true

structure RoundAccess (s : CPU) : Prop where
  read : ReadWindow s (workArea s).base 128
  write : WriteWindow s (workArea s).base 128
  exponent : ReadWindow s (exponentRegion s).base 32
  table : ReadWindow s (tableRegion s).base 40

theorem RoundAccess.advance {base : Addr} {s t : CPU} {obs}
    (r : RoundAccess s) (k : Pointers s t) (walk : Replay (imagesAt base) s obs t) : RoundAccess t := by
  constructor
  · rw [k.work_area]
    exact fun i h w => walk.keeps_access _ (r.read i h w)
  · rw [k.work_area]
    exact fun i h w => walk.keeps_access _ (r.write i h w)
  · rw [k.exponent_region]
    exact fun i h w => walk.keeps_access _ (r.exponent i h w)
  · rw [k.table_region]
    exact fun i h w => walk.keeps_access _ (r.table i h w)

theorem RoundAccess.child {base : Addr} {s : CPU} (m : RoundAccess s) (site : ProductSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : CallGrants (Crypto.Ed25519.ScalarMul.RISCV64.reordered (site.callee s)) := by
  let u := Crypto.Ed25519.ScalarMul.RISCV64.reordered (site.callee s)
  let r := site.child_binding pc
  have windowB : ReadWindow s (inputSlot s).base 32 := by
    intro off aligned fits
    change (Access.read (((workArea s).base + 32#64) + BitVec.ofNat 64 off) .double).permitted s.mem = _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
    exact m.read (32 + off) (by omega) (by omega)
  have windowR : ReadWindow s (resultSlot s).base 32 := by
    intro off aligned fits
    change (Access.read (((workArea s).base + 64#64) + BitVec.ofNat 64 off) .double).permitted s.mem = _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact m.read (64 + off) (by omega) (by omega)
  have windowTmp : ReadWindow s (squareSlot s).base 32 := by
    intro off aligned fits
    change (Access.read (((workArea s).base + 96#64) + BitVec.ofNat 64 off) .double).permitted s.mem = _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 96 = 96#64 from rfl, ← BitVec.ofNat_add]
    exact m.read (96 + off) (by omega) (by omega)
  constructor
  · change ReadWindow u (Crypto.P256.ModMul.RISCV64.leftRegion u).base 32
    unfold ReadWindow
    rw [r.lhs, r.memory]
    cases site
    · exact windowR
    · exact windowTmp
  · change ReadWindow u (Crypto.P256.ModMul.RISCV64.rightRegion u).base 32
    unfold ReadWindow
    rw [r.rhs, r.memory]
    cases site
    · exact windowR
    · exact windowB
  · change ReadWindow u (Crypto.P256.ModMul.RISCV64.constantRegion u).base 40
    unfold ReadWindow
    rw [r.table, r.memory]
    exact m.table
  · change WriteWindow u (Crypto.P256.ModMul.RISCV64.resultRegion u).base 32
    unfold WriteWindow
    rw [r.destination, r.memory]
    intro off aligned fits
    rw [site.dst_base]
    have h : s.reg 2 = (workArea s).base + 32#64 := by simp [workArea, BitVec.sub_add_cancel]
    rw [h, BitVec.add_assoc, BitVec.add_assoc]
    cases site
    · change (Access.write ((workArea s).base + (32#64 + (64#64 + BitVec.ofNat 64 off))) .double).permitted s.mem = _
      rw [← BitVec.add_assoc 32#64, show 32#64 + 64#64 = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_add]
      exact m.write (96 + off) (by omega) (by omega)
    · change (Access.write ((workArea s).base + (32#64 + (32#64 + BitVec.ofNat 64 off))) .double).permitted s.mem = _
      rw [← BitVec.add_assoc 32#64, show 32#64 + 32#64 = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]
      exact m.write (64 + off) (by omega) (by omega)
  · change ReadWindow u (Crypto.P256.ModMul.RISCV64.stackRegion u).base 32
    unfold ReadWindow
    rw [r.stack, r.memory]
    simp only [nestedStack, regionSlice,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact fun i h w => m.read i h (by omega)
  · change WriteWindow u (Crypto.P256.ModMul.RISCV64.stackRegion u).base 32
    unfold WriteWindow
    rw [r.stack, r.memory]
    simp only [nestedStack, regionSlice,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact fun i h w => m.write i h (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2800000 in
theorem gate_grants {s : CPU} (r : RoundAccess s) (i : Fin 256)
    (index : s.reg 20 = BitVec.ofNat 64 i.val) : DataGrants (examineBit ++ [skip]) s := by
  have access : (Access.read (exponentAddress s i) .double).permitted s.mem = true := by
    apply r.exponent (8 * (i.val / 64))
    · omega
    · have := i.isLt
      omega
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, trivial⟩
  have idx : s.reg 20#5 = BitVec.ofNat 64 i.val := index
  simpa (config := {decide := true}) [load, Crypto.X25519.Invert.RISCV64.scalar, Op.step, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, idx, exponent_offset,
    exponentAddress, BitVec.add_comm] using access

structure ReplayResources (base : Addr) (s : CPU) : Prop where
  code : Loaded (imagesAt base) s.mem
  execute : ∀ r : Image, CodeGrants ((imagesAt base).bytes r) ((imagesAt base).address r) s
  area : RoundAccess s

theorem ReplayResources.advance {base : Addr} {s t : CPU} {events}
    (r : ReplayResources base s) (pointers : Pointers s t) (path : Replay (imagesAt base) s events t) :
    ReplayResources base t :=
  ⟨path.keeps_code r.code, fun r' => path.keeps_exec (r.execute r'), r.area.advance pointers path⟩

theorem RoundAccess.copy {s : CPU} (m : RoundAccess s) : DataGrants saveSquare s := by
  rw [show saveSquare = Crypto.X25519.Invert.RISCV64.copyPrefix 2 2 64 32 2 2 4 by decide +kernel]
  apply copy_data _ _ _ _ _ _ _ _ (by decide) (by decide)
  · intro i hi
    have h := m.read (32 + (64 + 8 * i)) (by omega) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    simpa only [workArea, show BitVec.ofNat 64 32 = 32#64 by rfl, BitVec.sub_add_cancel] using h
  · intro i hi
    have h := m.write (32 + (32 + 8 * i)) (by omega) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    simpa only [workArea, show BitVec.ofNat 64 32 = 32#64 by rfl, BitVec.sub_add_cancel] using h

def productTrace (s : CPU) : List (List Access) :=
  let square := savedSquare (ProductSite.square.out s)
  (ProductSite.square.trace s ++ observations saveSquare (ProductSite.square.out s) ++ observations (examineBit ++ [skip]) square) ++
    (if bitTaken square then ProductSite.multiply.trace (gate square) else [])

def cycleTrace (s : CPU) : List (List Access) := productTrace s ++ observations latch (products s)

theorem gate_run (s : CPU) : Crypto.X25519.Invert.RISCV64.execute (examineBit ++ [skip]) s = gate s := by
  unfold Crypto.X25519.Invert.RISCV64.execute gate run
  rw [List.foldl_append]
  rfl

attribute [local irreducible] ProductSite.out gate in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5200000 in
theorem products_replay {base : Addr} {s : CPU} (res : ReplayResources base s) (i : Fin 256)
    (pc : s.pc = base + 86#64) (index : s.reg 20 = BitVec.ofNat 64 i.val)
    (ready : RoundReady s) : Replay (imagesAt base) s (productTrace s) (products s) := by
  let square := savedSquare (ProductSite.square.out s)
  let tested := gate square
  have even : base.toNat % 2 = 0 := (res.execute .power).align
  have squared := ProductSite.square.product_effect pc ready (ProductSite.square.aligned_return even pc)
  have inner := ProductSite.square.linked pc res.code (res.execute .power) (res.execute .multiply)
    (res.area.child .square pc)
  have mid := res.advance squared.pointers inner
  have midPC : (ProductSite.square.out s).pc = base + 98#64 := by rw [squared.pc, pc, BitVec.add_assoc]; rfl
  have copied := fragment_replay copy_checked midPC mid.code (mid.execute .power) mid.area.copy
  have front := inner.append copied
  have squared := squared.completed ready
  have next := res.advance squared.pointers front
  have gatePC : square.pc = base + 114#64 := by rw [squared.pc, pc, BitVec.add_assoc]; rfl
  have counter := squared.counter.trans index
  have walk := fragment_replay gate_checked gatePC next.code (next.execute .power)
    (gate_grants next.area i counter)
  have trace : Replay (imagesAt base) square (observations (examineBit ++ [skip]) square) tested := by
    change Replay (imagesAt base) square _ (gate square)
    rw [← gate_run]
    exact walk
  change Replay (imagesAt base) s
    ((ProductSite.square.trace s ++ observations saveSquare (ProductSite.square.out s) ++ observations (examineBit ++ [skip]) square) ++
      (if bitTaken square then ProductSite.multiply.trace tested else []))
    (if bitTaken square then ProductSite.multiply.out tested else tested)
  cases branch : bitTaken square
  · simp only [branch, Bool.false_eq_true, if_false, List.append_nil]
    exact front.append trace
  · simp only [if_pos (show bitTaken square = true from branch)]
    obtain ⟨edge, mem, regs⟩ := gate_effect square i counter
    have p : Pointers square tested := ⟨regs _ (by decide), regs _ (by decide), regs _ (by decide), regs _ (by decide)⟩
    have taken : (square.mem.read64 (exponentAddress square i)).getLsbD (i.val % 64) = true := by
      have fits : i.val < 2 ^ 64 := by have := i.isLt; omega
      unfold bitTaken at branch
      rw [counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at branch
      exact branch
    have pc : tested.pc = base + BitVec.ofNat 64 ProductSite.multiply.offset := by
      rw [edge, if_pos taken, gatePC, BitVec.add_assoc]
      rfl
    have m := next.advance p trace
    exact (front.append trace).append (ProductSite.multiply.linked pc m.code (m.execute .power) (m.execute .multiply)
      (m.area.child .multiply pc))

theorem cycle_replay {base : Addr} {s : CPU} (res : ReplayResources base s) (i : Fin 256)
    (pc : s.pc = base + 86#64) (index : s.reg 20 = BitVec.ofNat 64 i.val)
    (ready : RoundReady s) : Replay (imagesAt base) s (cycleTrace s) (cycle s) := by
  have first := products_replay res i pc index ready
  have state := (products_effect (res.execute .power).align s i pc index ready).1
  have env := res.advance state.pointers first
  have loc : (products s).pc = base + 150#64 := by rw [state.pc, pc, BitVec.add_assoc]; rfl
  have tail := fragment_replay latch_checked loc env.code (env.execute .power) (show DataGrants latch (products s) from
    ⟨rfl, rfl, trivial⟩)
  exact first.append tail

def loopTrace : Nat → CPU → List (List Access)
  | 0, _ => []
  | n + 1, s => cycleTrace s ++ loopTrace n (cycle s)

attribute [local irreducible] cycle cycleTrace

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5000000 in
theorem loop_replay {base : Addr} (n : Nat) (s : CPU) (res : ReplayResources base s)
    (fits : n ≤ 256) (pc : 0 < n → s.pc = base + 86#64)
    (index : 0 < n → s.reg 20 = BitVec.ofNat 64 (n - 1)) (ready : RoundReady s) :
    Replay (imagesAt base) s (loopTrace n s) (runRounds n s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n recur =>
    let i : Fin 256 := ⟨n, by omega⟩
    let next := cycle s
    have top := pc (Nat.succ_pos n)
    have count := index (Nat.succ_pos n)
    have did := cycle_effect (res.execute .power).align s i top count ready
    have one := cycle_replay res i top count ready
    have nextPC (more : 0 < n) : next.pc = base + 86#64 := by
      rw [show next.pc = _ from did.pc, if_pos more]
      exact top
    have nextIndex (more : 0 < n) : next.reg 20 = BitVec.ofNat 64 (n - 1) :=
      did.index.trans (Crypto.P256.ModPow.next_index n more)
    exact one.append (recur next (res.advance did.pointers one) (by omega) nextPC nextIndex did.ready)

end Crypto.Secp256k1.ModPow.RISCV64
