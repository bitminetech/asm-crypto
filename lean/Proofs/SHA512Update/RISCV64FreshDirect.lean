import Proofs.SHA512Update.RISCV64Short
import Proofs.SHA512Update.RISCV64Direct
import Proofs.SHA512Blocks.RISCV64OrdinaryTailEntry

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64 (execute Op PublicFlow)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.SHA512Block.RISCV64 (scalar SegmentAccess seedUpdateInput wordOffset)
open Crypto.SHA512Blocks.RISCV64 (Subcall returned snapshot)
open Crypto.SHA512Blocks.RISCV64.Caller (fullBuffersCode directEntry directCallCode storeCount
  pointCount countDispatch skipBlocksImage skipBlocksCode UpdateTailPlacement tailStart tailEnd tailReturned)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace BorrowedPhase)
open Crypto.Reference.SHA512Blocks (readState sha512Blocks)

private theorem direct_buffers_keep (s : CPU) :
    let out := execute fullBuffersCode s
    out.reg 8#5 = s.reg 8#5 ∧ out.reg 18#5 = s.reg 18#5 ∧
      out.reg 9#5 = s.reg 9#5 + (s.reg 12#5 <<< 7) := by
  simp (config := {decide := true}) [fullBuffersCode, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_comm]

private theorem direct_call_keep (s : CPU) :
    (directEntry s).reg 8#5 = s.reg 8#5 ∧ (directEntry s).reg 18#5 = s.reg 18#5 ∧
      (directEntry s).reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [directEntry, directCallCode, storeCount, pointCount,
    countDispatch, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg]

theorem direct_returns {base : Addr} {scope : BorrowScope} {s : CPU} {n : Nat}
    (opening : Opening base s) (empty : fill s = 0#64)
    (gate : SegmentAccess skipBlocksImage skipBlocksCode (described s) (afterGate s))
    (rights : ScopedPermissions scope s.mem)
    (dispatch : DirectPlacement (afterGate s)) (active : messageCount s >>> 7 ≠ 0#64)
    (plan : UpdateTailPlacement (returned (directTarget (afterGate s)) (messageCount s >>> 7).toNat) n)
    (fit : n ≤ 127)
    (amount : (tailStart (returned (directTarget (afterGate s)) (messageCount s >>> 7).toNat)).reg 6#5 =
      BitVec.ofNat 64 n)
    (apart : ∀ i < n, let start := tailStart (returned (directTarget (afterGate s)) (messageCount s >>> 7).toNat)
      n ≤ (start.reg 9#5 + BitVec.ofNat 64 i - start.reg 7#5).toNat)
    (stack : (tailEnd (returned (directTarget (afterGate s)) (messageCount s >>> 7).toNat) n).reg 2#5 =
      s.reg 2#5 - 112#64)
    (even : (s.reg 1#5).toNat % 2 = 0)
    (saved : ∀ i : Fin 13, let stop := tailEnd (returned (directTarget (afterGate s)) (messageCount s >>> 7).toNat) n
      stop.mem.read64 (stop.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register) :
    let k := messageCount s >>> 7
    let c := directTarget (afterGate s)
    let tail := returned c k.toNat
    let out := tailReturned tail n
    BorrowedPhase scope.protected s out ∧ ReturnResult s (tailEnd tail n) out ∧ tail.pc = base + 162#64 ∧
      (∀ i : Fin 8, tail.mem.read64 (s.reg 10#5 + wordOffset i.val) =
        (sha512Blocks (readState (snapshot c k).state) (snapshot c k).data.toArray k.toNat).2.words.get i) ∧
      (∀ i : Fin n, out.mem.read8 (s.reg 10#5 + 72#64 + BitVec.ofNat 64 i.val) =
        tail.mem.read8 (seedUpdateInput s + (k <<< 7) + BitVec.ofNat 64 i.val)) := by
  let t := afterGate s
  let c := directTarget t
  let k := messageCount s >>> 7
  let tail := returned c k.toNat
  obtain ⟨front, site, _, ctx, src, _, number⟩ := gate_from_fresh (scope := scope) opening empty gate
  obtain ⟨_, frontPath⟩ := front rights
  have part := BorrowedSailTrace.fromPoly frontPath
  have available := rights.preserved part.permissions
  obtain ⟨ev, native, _, _⟩ := direct_compression_matched dispatch dispatch available available ⟨rfl, fun _ _ => rfl⟩
  have count : t.reg 12#5 = k := number
  have core : Subcall c k := count ▸ dispatch.core
  have trace : BorrowedSailTrace scope.protected t ev tail :=
    (congrArg (fun q : Addr => BorrowedSailTrace scope.protected t ev (returned c q.toNat)) count).mp native
  have here : t.pc = base + 144#64 := site.trans (congrArg (base + ·) (if_neg active))
  have entry := direct_entry here
  have abi := core.abi
  have buf := direct_buffers_keep t
  have call := direct_call_keep (directPrepared t)
  have context : tail.reg 8#5 = s.reg 10#5 := (abi.saved 1).trans (call.1.trans (buf.1.trans ctx))
  have source : tail.reg 9#5 = seedUpdateInput s + (k <<< 7) := by
    have c := (abi.saved 2).trans (call.2.2.trans buf.2.2)
    rw [src, number] at c
    exact c
  obtain ⟨finish, result, moved, _⟩ := tail_returns (scope := scope) plan fit amount apart stack even saved
  obtain ⟨_, rear⟩ := finish (available.preserved trace.permissions)
  refine ⟨⟨_, (part.append trace).append (BorrowedSailTrace.fromPoly rear)⟩, result,
    abi.pc.trans entry.ret, ?_, ?_⟩
  · intro i
    have word := (core.reference i).2
    rw [entry.context, ctx] at word
    exact word
  · intro i
    have byte := moved i
    rw [context, source] at byte
    exact byte

end Crypto.SHA512Update.RISCV64
