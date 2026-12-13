import Proofs.BlsG2Compress.X86ADXInvocation
import Proofs.Poly1305.X86MacStart

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter execute_append push_grants)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFp2Sgn0.X86_64 (foldWord)
open Crypto.BlsFp2SignBit.X86_64.ADX (fold_effect reduceOne)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)

private theorem push_permissions {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (checked : Crypto.Poly1305.X86_64.DataGrants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s) :
    DataGrants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons first rest ih => exact ⟨checked.1, ih _ checked.2⟩

private theorem capture_grants {base : Val} (c : Invocation base) : DataGrants c.authority capture c.cpu := by
  rw [capture, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_permissions _ _ (push_grants _ _ _ c.live ?_), ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fit j byte bounded
    have offset : i < 48 := fit
    have equal : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (frame c.cpu).base + BitVec.ofNat 64 (1776 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [frame, stack, Crypto.HMACSHA256.stackRegion, BitVec.toNat_sub, BitVec.toNat_add,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [equal]
    exact c.writeFrame _ (caller_region_contains_offset _ (frame_valid c) _ (by change _ < 1784; omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

private theorem fold_grants {base : Val} (c : Invocation base) (s : Cpu) (live : s.ms = none)
    (off n : Nat) (p : s.regs.get .rcx = (input c.cpu).base + BitVec.ofNat 64 off)
    (fit : off + 8 * n ≤ 288) : DataGrants c.authority (List.replicate n foldWord).flatten s := by
  induction n generalizing s off with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, data_grants_append]
    have effect : execute foldWord s = {s with
        regs := (s.regs.set .rax (reduceOne s)).set .rcx (s.regs.get .rcx + 8#64)
        flags := Flags.logic .q (reduceOne s) (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor+1}
        rip := s.rip+7#64} := fold_effect s live
    constructor
    · refine ⟨⟨[⟨false, s.regs.get .rcx, 8⟩], ?_, ?_⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
      · simp [foldWord, Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
          Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
      · rintro a seen pByte ⟨j, width, rfl⟩
        obtain rfl := List.mem_singleton.mp seen
        change j < 8 at width
        change canonical (s.regs.get .rcx + BitVec.ofNat 64 j) = true ∧ _
        rw [p, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact c.readInput _ (caller_region_contains_offset _ c.validInput _ (by change _ < 288; omega))
    · apply ih (execute foldWord s) (by rw [effect]; exact live) (off + 8) _ (by omega)
      rw [effect]
      simp [Regs.get_set_same, p, BitVec.ofNat_add, BitVec.add_assoc]

private theorem scan_grants {base : Val} (c : Invocation base) (s : Cpu) (live : s.ms = none)
    (pointer : s.regs.get .rbx = (input c.cpu).base) : DataGrants c.authority scan s := by
  rw [scan, data_grants_append]
  constructor
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  · have shape := start_scan s live
    exact fold_grants c _ (by rw [shape]; exact live) 192 12
      (by rw [shape]; simp [Regs.get_set_same, Regs.get_set_ne, pointer]) (by decide)

private theorem mark_grants (a : Authority) (s : Cpu) : DataGrants a mark s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩

def zMask (m : Mem) (p : Val) : Val := if ((readLimbs m p).orReduce ||| (readLimbs m (p+48#64)).orReduce) = 0#64 then 192#64 else 128#64

theorem head_effect {base : Val} (c : Invocation base) : Cursor base c.cpu (headEnd c.cpu) 134 ∧
    (headEnd c.cpu).regs.get .r12 = zMask (captured c.cpu).mem ((input c.cpu).base+192#64) := by
  have cap := capture_effect c.cpu c.live
  have fold := scan_effect (captured c.cpu) cap.live
  have flag := mark_effect (scanned (captured c.cpu)) fold.live
  have exactHead : headEnd c.cpu = marked (scanned (captured c.cpu)) := by
    simp [headEnd, head, execute_append, captured, scanned, marked]
  rw [exactHead]
  refine ⟨⟨?_, flag.stack.trans (fold.stack.trans cap.stack), flag.input.trans (fold.input.trans cap.input),
    flag.output.trans (fold.output.trans cap.output), flag.live⟩, ?_⟩
  · rw [flag.pc, fold.pc, cap.pc, c.atEntry, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [flag.mask, fold.reduced, cap.input, zMask, input, BitVec.add_assoc,
      show 192#64 + 48#64 = 240#64 from rfl]

theorem prefix_replay {base : Val} (c : Invocation base) :
    ∃ events, LinkedReplay (family base) c.authority c.cpu events (headEnd c.cpu) ∧
      events = wrapperEvents head c.cpu := by
  have cap := capture_effect c.cpu c.live
  have fold := scan_effect (captured c.cpu) cap.live
  have data : DataGrants c.authority head c.cpu := by
    rw [head, data_grants_append, data_grants_append]
    exact ⟨⟨capture_grants c, scan_grants c _ cap.live cap.input⟩, mark_grants c.authority _⟩
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.atEntry
  obtain ⟨events, pre, _, seen⟩ := wrapper_replay wrapper_fragments.1 pc (c.loaded .wrapper)
    (c.codeRights .wrapper) data (head_effect c).1.live
  exact ⟨events, pre, seen⟩

end Crypto.BlsG2Compress.X86_64.ADX
