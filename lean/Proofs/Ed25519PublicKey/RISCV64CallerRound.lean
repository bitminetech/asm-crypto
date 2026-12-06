import Proofs.Ed25519PublicKey.RISCV64CallerRoundMemory
import Proofs.Ed25519PublicKey.RISCV64PointMulRegisters

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure PointRoundReady (base sp scalar : Addr) (index : Fin 256) (s : CPU) : Prop where
  memory : PointRoundMemory base sp scalar s
  pc : s.pc = base + 172#64
  stack : s.reg 2#5 = sp
  scalarPtr : s.reg 9#5 = scalar
  counter : s.reg 18#5 = BitVec.ofNat 64 index.val

structure PointRoundCoreReady {P : Addr → Prop} (base sp scalar : Addr) (s : CPU) where
  calls : PointMulIterationCalls s
  doubleCall : SegmentAccess pointDoubleCallImage pointDoubleCall s (doubleEntry s)
  doubling : PointCorePlacement .doubling (doubleEntry s)
  addCall : SegmentAccess pointAddCallImage pointAddCall (mulDoubled s) (addEntry (mulDoubled s))
  addition : PointCorePlacement .addition (addEntry (mulDoubled s))
  prefixRun : BorrowedPhase P s (mulAdded s)
  memory : PointRoundMemory base sp scalar (mulAdded s)
  pc : (mulAdded s).pc = base + 190#64
  stack : (mulAdded s).reg 2#5 = sp

set_option maxRecDepth 8192 in
noncomputable def pointRoundCore_ready {base sp scalar : Addr} {i : Fin 256} {s : CPU}
    (entry : PointRoundReady base sp scalar i s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    @PointRoundCoreReady scope.protected base sp scalar s := by
  let u := mulDoubled s
  have d := entry.memory.double entry.pc entry.stack
  have dInput := doubleRound_fromMemory d rights
  have dEntry := doubleEntry_args s
  have dReturn := pointCore_abi .doubling (doubleEntry s) dInput.1 dInput.2.2
  have uStack : u.reg 2#5 = sp := dReturn.stack.trans (dEntry.stack.trans entry.stack)
  have uPC : u.pc = base + 180#64 := by
    rw [show u.pc = _ from dReturn.returns, dEntry.link, entry.pc, BitVec.add_assoc]
    rfl
  have dEven : s.pc.toNat % 2 = 0 := by rw [entry.pc]; exact forwardEven base 172 d.aligned (by decide)
  let dCall := pointDoubleCall_fromText d.text d.pc dEven
  have dEnter := doubleCall_borrowed s dCall rights
  have dCore := pointCore_borrowed .doubling (doubleEntry s) dInput.2.1 (rights.preserved dEnter.permissions)
  have dRun : BorrowedPhase scope.protected s u := dEnter.trans dCore
  have mid := entry.memory.follow dRun
  have rightU := rights.preserved dRun.permissions
  have a := mid.add uPC uStack
  have aInput := addRound_fromMemory a rightU
  have aEntry := addEntry_args u
  have aReturn := pointCore_abi .addition (addEntry u) aInput.1 aInput.2.2
  have vStack : (mulAdded s).reg 2#5 = sp := aReturn.stack.trans (aEntry.stack.trans uStack)
  have vPC : (mulAdded s).pc = base + 190#64 := by
    rw [show (mulAdded s).pc = _ from aReturn.returns, aEntry.link, uPC, BitVec.add_assoc]
    rfl
  have aEven : u.pc.toNat % 2 = 0 := by rw [uPC]; exact forwardEven base 180 a.aligned (by decide)
  let aCall := pointAddCall_fromText a.text a.pc aEven
  have aEnter := addCall_borrowed u aCall rightU
  have through := dRun.trans aEnter
  have aCore := pointCore_borrowed .addition (addEntry u) aInput.2.1 (rights.preserved through.permissions)
  have ran : BorrowedPhase scope.protected s (mulAdded s) := through.trans aCore
  exact ⟨⟨dInput.1, dInput.2.2, aInput.1, aInput.2.2⟩, dCall, dInput.2.1, aCall, aInput.2.1,
    ran, entry.memory.follow ran, vPC, vStack⟩

set_option maxRecDepth 8192 in
noncomputable def pointRound_geometry {base sp scalar : Addr} {i : Fin 256} {s : CPU}
    (entry : PointRoundReady base sp scalar i s) {P}
    (core : @PointRoundCoreReady P base sp scalar s) : PointMulIterationGeometry s := by
  have room := entry.memory.work.ram.noWrap
  have valid : (s.reg 2#5).toNat + 128 < 2^64 := by rw [entry.stack]; omega
  have calls := core.calls
  have count := mulSelected_index_of_calls s calls.beforeDouble calls.doubleFrame calls.beforeAdd calls.addFrame
  exact pointMulIterationGeometry s calls.beforeDouble calls.doubleFrame calls.beforeAdd calls.addFrame
    valid i (count.trans entry.counter)

structure CallerPointRound (base sp scalar : Addr) (s : CPU) where
  geometry : PointMulIterationGeometry s
  placement : PointMulIterationPlacement s
  latchPC : (mulSelected s).pc = base + 252#64

set_option maxRecDepth 8192 in
noncomputable def pointRound_admitted {base sp scalar : Addr} {i : Fin 256} {s : CPU}
    (entry : PointRoundReady base sp scalar i s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    CallerPointRound base sp scalar s := by
  let core := pointRoundCore_ready entry rights
  let g := pointRound_geometry entry core
  let v := mulAdded s
  let w := mulMasked s
  let z := mulSelected s
  have rightV := rights.preserved core.prefixRun.permissions
  have ptr : v.reg 9#5 = scalar := (mulAdded_keeps s g 9#5 (.inr rfl)).trans entry.scalarPtr
  have counter : v.reg 18#5 = BitVec.ofNat 64 i.val := (mulAdded_index s g).trans entry.counter
  let mask := core.memory.mask core.pc ptr i counter
  have ranMask := pointMask_borrowed v mask rightV
  have wMem := core.memory.follow ranMask
  have view := pointMask_effect v
  have wPC : w.pc = base + 222#64 := by
    rw [show w.pc = _ from view.pc, show v.pc = _ from core.pc, BitVec.add_assoc]
    rfl
  have cursor : w.reg 7#5 = sp := view.start.trans core.stack
  have limit : w.reg 28#5 = w.reg 7#5 + 128#64 := by
    rw [show w.reg 7#5 = _ from view.start]
    exact view.limit
  have room : (v.reg 2#5).toNat + 128 < 2^64 := by
    have h := core.memory.work.ram.noWrap
    rw [core.stack]
    omega
  have nowrap : (w.reg 7#5).toNat + 128 < 2^64 := by
    rw [show w.reg 7#5 = _ from view.start]
    exact room
  let select := wMem.select wPC cursor (scalarBit v) view.mask limit
  have rightW := rightV.preserved ranMask.permissions
  have code (j : Nat) (bound : j < Crypto.Keccak256.byteLength pointSelectImage + 2) :
      scope.protected (w.pc + BitVec.ofNat 64 j) := by
    have executable := (select.iterate ⟨0, by decide⟩).placement.executable
    exact rightW.exec _ ((allPerm_true_iff _ _ _ _).mp executable j bound)
  have ranSelect : BorrowedPhase scope.protected w z :=
    ⟨_, selectLoop_borrowedPublic (scalarBit v) view.mask limit nowrap select code rightW⟩
  have zPC : z.pc = base + 252#64 := by
    have result := selectLoop_effect w (scalarBit v) view.mask limit nowrap 16 (by decide)
    rw [show z.pc = _ from result.pc, if_neg (by decide : ¬ 16 < 16), wPC, BitVec.add_assoc]
    rfl
  let latch := scalarLatch_fromText (wMem.follow ranSelect).text zPC wMem.aligned
  exact ⟨g, ⟨core.doubleCall, core.calls.beforeDouble, core.doubling, core.addCall, core.calls.beforeAdd,
    core.addition, mask, select, room, latch⟩, zPC⟩

end Crypto.Ed25519.PublicKey.RISCV64
