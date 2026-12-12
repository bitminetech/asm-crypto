import Proofs.KzgRootsOfUnity.Qualified.ARMIteration
import Proofs.KzgRootsOfUnity.Qualified.ARMGrants

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrMul.ARM64 (Operands constantAddr modulusRegion)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open EthLib.Cryptography.Bls (Fr)

theorem read_block (m : Memory) (region : Region) (wellFormed : region.Valid) (room : 32 ≤ region.bytes)
    (readable : ∀ p, region.Contains p → m.canRead p 1 = true) : ReadBlock m region.base := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using caller_region_read m region wellFormed readable 0 8 (by omega)
  · exact caller_region_read m region wellFormed readable 8 8 (by omega)
  · exact caller_region_read m region wellFormed readable 16 8 (by omega)
  · exact caller_region_read m region wellFormed readable 24 8 (by omega)

theorem write_block (m : Memory) (region : Region) (wellFormed : region.Valid) (room : 32 ≤ region.bytes)
    (writable : ∀ p, region.Contains p → m.canWrite p 1 = true) : WriteBlock m region.base := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using caller_region_write m region wellFormed writable 0 8 (by omega)
  · exact caller_region_write m region wellFormed writable 8 8 (by omega)
  · exact caller_region_write m region wellFormed writable 16 8 (by omega)
  · exact caller_region_write m region wellFormed writable 24 8 (by omega)

def pointRegion (s : State) : Region := ⟨s.sp + 32#64, 32⟩

structure LoopInputs (base : Word) (s : State) (order i : Nat) : Prop where
  location : s.pc = base + 0xb8#64
  publicOrder : s.readReg64 .x20 = BitVec.ofNat 64 order
  index : s.readReg64 .x21 = BitVec.ofNat 64 i
  nonzero : 0 < i
  bound : i ≤ order
  machineBound : order ≤ 2 ^ 32
  live : s.status = .Running
  rootCode : (imageAt base .roots).CodeLoaded s.mem
  multiplyCode : (imageAt base .multiply).CodeLoaded s.mem
  extent : (outputRegion (s.readReg64 .x19) order).Valid
  pointValid : (pointRegion s).Valid
  poolValid : (modulusRegion (multiplyBase base)).Valid
  tableRead : ∀ p, (outputRegion (s.readReg64 .x19) order).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (outputRegion (s.readReg64 .x19) order).Contains p → s.mem.canWrite p 1 = true
  pointRead : ∀ p, (pointRegion s).Contains p → s.mem.canRead p 1 = true
  poolRead : ∀ p, (modulusRegion (multiplyBase base)).Contains p → s.mem.canRead p 1 = true
  pointSeparate : (pointRegion s).Disjoint (outputRegion (s.readReg64 .x19) order)
  poolSeparate : (modulusRegion (multiplyBase base)).Disjoint (outputRegion (s.readReg64 .x19) order)
  pointValue : (readLimbs s.mem (pointRegion s).base).value = encodeValue (root order)
  modulus : readLimbs s.mem (modulusRegion (multiplyBase base)).base = modulusWords
  inverse : s.mem.read64 ((modulusRegion (multiplyBase base)).base + 32#64) = BitVec.ofNat 64 negInverse
  written : Prefix s.mem (s.readReg64 .x19) order i

set_option maxRecDepth 8192 in
theorem LoopInputs.operands {base : Word} {s : State} {order i : Nat} (a : LoopInputs base s order i)
    (more : i < order) : Operands (calledProduct s) := by
  obtain ⟨out, left, point, memory, _, _⟩ :=
    product_registers s i a.nonzero (a.bound.trans a.machineBound) a.index
  have entered : (afterCompare s).pc = base + 0xc0#64 := by
    rw [compare_address a.location a.publicOrder a.index a.bound a.machineBound, if_neg more.ne]
  have cmp := compare_path a.location a.rootCode a.live
  have active : (afterCompare s).status = .Running := by rw [compare_effect]; exact a.live
  have productPc : (calledProduct s).pc = multiplyBase base :=
    (product_entry entered (cmp.keeps_code a.rootCode) active).2.1
  have modulusAt : constantAddr (calledProduct s) = (modulusRegion (multiplyBase base)).base := by
    rw [constantAddr, productPc]
    rfl
  have leftIndex : i - 1 < order := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left, memory]
    exact read_block s.mem _ (element_valid a.extent leftIndex) (by rfl)
      (fun p h => a.tableRead p (element_contains a.extent leftIndex h))
  · rw [point, memory]
    exact read_block s.mem _ a.pointValid (by rfl) a.pointRead
  · rw [modulusAt, memory]
    exact read_block s.mem _ a.poolValid (by change 32 ≤ 40; decide) a.poolRead
  · rw [modulusAt, memory]
    exact a.modulus
  · rw [modulusAt, memory]
    exact caller_region_read _ _ a.poolValid a.poolRead 32 8 (by change 32 + 8 ≤ 40; decide)
  · rw [modulusAt, memory]
    exact a.inverse
  · rw [out, memory]
    exact write_block s.mem _ (element_valid a.extent more) (by rfl)
      (fun p h => a.tableWrite p (element_contains a.extent more h))
  · rw [point, memory]
    have result := a.pointValue
    change (readLimbs s.mem (s.sp + 32#64)).value = _ at result
    rw [result]
    exact encoded_canonical _

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
