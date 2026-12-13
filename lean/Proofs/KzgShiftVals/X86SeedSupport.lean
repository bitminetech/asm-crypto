import Proofs.KzgFrInverse.X86One
import Proofs.KzgFrInverse.X86CopySupport

namespace Crypto.Kzg.ShiftVals.X86_64

open Crypto.Kzg.FrInverse.X86_64 (copyOne copyOneWord insertedLiteral literalCopyState literal_copy_cursors literal_copy_effect data_pair_grants)

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copiedMemory copied_words_memory)

theorem inserted_memory (s : Cpu) :
    (insertedLiteral s).mem = copiedMemory 4 s.mem (s.regs.get .rcx) (s.regs.get .rdx) := by
  simp (config := {decide := true}) only [insertedLiteral, literalCopyState, copiedMemory,
    Regs.get_set_ne, BitVec.add_assoc]
  have source : s.regs.get .rcx + (0 : Val) = s.regs.get .rcx := BitVec.add_zero _
  have destination : s.regs.get .rdx + (0 : Val) = s.regs.get .rdx := BitVec.add_zero _
  rw [source, destination]
  rfl

theorem initialized_words (s : Cpu) (srcValid : (copyRegion (s.regs.get .rcx) 4).Valid)
    (dstValid : (copyRegion (s.regs.get .rdx) 4).Valid)
    (separate : (copyRegion (s.regs.get .rcx) 4).Disjoint (copyRegion (s.regs.get .rdx) 4)) :
    byteView (insertedLiteral s).mem = writeWords (byteView s.mem) (s.regs.get .rdx)
      (fun i => (byteView s.mem).read64 (s.regs.get .rcx + BitVec.ofNat 64 (8 * i))) 4 := by
  rw [inserted_memory]
  exact copied_words_memory 4 s.mem _ _ srcValid dstValid separate

theorem inserted_regs (s : Cpu) (reg : GPR) (different : GPR.rax ≠ reg) :
    (insertedLiteral s).regs.get reg = s.regs.get reg := by
  simp only [insertedLiteral, literalCopyState, Regs.get_set_ne _ _ _ _ different]

theorem inserted_live (s : Cpu) : (insertedLiteral s).ms = s.ms := rfl

theorem inserted_pc (s : Cpu) : (insertedLiteral s).rip = s.rip + 30#64 := by
  simp only [insertedLiteral, literalCopyState, BitVec.add_assoc]
  rfl

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.ARM64.Imported (DataAccess)

def OneAccess (s : Cpu) (offset : Val) (write : Bool) : DataAccess :=
  ⟨write, s.regs.get (if write then .rdx else .rcx) + offset, 8⟩

theorem one_load_seen (s : Cpu) (off : Val) (len : Nat) :
    localAccesses s ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩ =
      some [OneAccess s off false] := by
  simp [OneAccess, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem one_store_seen (s : Cpu) (off : Val) (len : Nat) :
    localAccesses s ⟨.mov .q (.mem {base := some .rdx, disp := off}) (.reg .rax), len⟩ =
      some [OneAccess s off true] := by
  simp [OneAccess, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem one_load_public (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none) :
    let op : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩
    (step op s).rip = s.rip + BitVec.ofNat 64 len ∧
      (step op s).regs.get .rdx = s.regs.get .rdx := by
  dsimp only
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx)]

theorem copy_one_word_grants {a : Authority} (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none)
    (read : DataPermitted a (OneAccess s off false)) (write : DataPermitted a (OneAccess s off true)) :
    DataGrants a (copyOneWord off len) s := by
  refine ⟨data_pair_grants (one_load_seen s off len) read, data_pair_grants (one_store_seen _ off len) ?_, trivial⟩
  unfold OneAccess
  change DataPermitted a ⟨true, (step _ s).regs.get .rdx + off, 8⟩
  rw [(one_load_public s off len live).2]
  exact write

set_option maxHeartbeats 900000 in
theorem copy_one_grants {a : Authority} (s : Cpu) (live : s.ms = none)
    (read : ∀ off : Nat, off + 8 ≤ 32 → DataPermitted a (OneAccess s (BitVec.ofNat 64 off) false))
    (write : ∀ off : Nat, off + 8 ≤ 32 → DataPermitted a (OneAccess s (BitVec.ofNat 64 off) true)) :
    DataGrants a copyOne s := by
  let t := literalCopyState s 0 3
  let u := literalCopyState t 8 4
  let v := literalCopyState u 16 4
  have preserve (z : Cpu) (off : Val) (len : Nat) (addr : Val) (write : Bool) :
      OneAccess (literalCopyState z off len) addr write = OneAccess z addr write := by
    obtain ⟨src, dst, _⟩ := literal_copy_cursors z off len
    cases write <;> simp only [OneAccess, Bool.false_eq_true, if_false, if_true, src, dst]
  rw [copyOne, data_grants_append, data_grants_append, data_grants_append]
  simp only [execute_append]
  have second := literal_copy_effect (literalCopyState s 0 3) 8 4 live
  have third := literal_copy_effect (literalCopyState (literalCopyState s 0 3) 8 4) 16 4 live
  rw [literal_copy_effect s 0 3 live, second, third]
  have grant (state : Cpu) (off : Nat) (len : Nat) (fit : off + 8 ≤ 32) (alive : state.ms = none)
      (same : ∀ wr : Bool, OneAccess state (BitVec.ofNat 64 off) wr = OneAccess s (BitVec.ofNat 64 off) wr) :
      DataGrants a (copyOneWord (BitVec.ofNat 64 off) len) state :=
    copy_one_word_grants state _ len alive ((same false).symm ▸ read _ fit) ((same true).symm ▸ write _ fit)
  have recurrence (z : Cpu) (atPos : Val) (len off : Nat) (wr : Bool) :
      OneAccess (literalCopyState z atPos len) (BitVec.ofNat 64 off) wr = OneAccess z (BitVec.ofNat 64 off) wr :=
    preserve z atPos len _ wr
  exact ⟨⟨⟨grant s 0 3 (by decide) live (fun _ => rfl),
    grant t 8 4 (by decide) live (recurrence s 0 3 8)⟩,
    grant u 16 4 (by decide) live (fun wr => (recurrence t 8 4 16 wr).trans (recurrence s 0 3 16 wr))⟩,
    grant v 24 4 (by decide) live (fun wr => (recurrence u 16 4 24 wr).trans
      ((recurrence t 8 4 24 wr).trans (recurrence s 0 3 24 wr)))⟩

open X86
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (localAccesses)

private theorem public_one_word (off : Val) (len : Nat) {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    publicEvents (copyOneWord off len) s = publicEvents (copyOneWord off len) t := by
  let load : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩
  let store : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := off}) (.reg .rax), len⟩
  have facts (u : Cpu) (live : u.ms = none) :
      publicEvents (copyOneWord off len) u =
        [(u.rip, load, [(⟨false, u.regs.get .rcx + off, 8⟩ : DataAccess)]),
         (u.rip + BitVec.ofNat 64 len, store, [(⟨true, u.regs.get .rdx + off, 8⟩ : DataAccess)])] := by
    change [(u.rip, load, (localAccesses u load).getD []),
      ((step load u).rip, store, (localAccesses (step load u) store).getD [])] = _
    have loadSeen : localAccesses u load = some [OneAccess u off false] := one_load_seen u off len
    have storeSeen : localAccesses (step load u) store = some [OneAccess (step load u) off true] := one_store_seen _ off len
    have effects := one_load_public u off len live
    rw [loadSeen, storeSeen]
    simp only [OneAccess, Option.getD_some, if_true, Bool.false_eq_true, if_false]
    rw [show (step load u).rip = _ from effects.1, show (step load u).regs.get .rdx = _ from effects.2]
  rw [facts s liveS, facts t liveT, pc, src, dst]

private def oneSites : List (Val × Nat) := [(0, 3), (8, 4), (16, 4), (24, 4)]

theorem copy_one_public {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    publicEvents copyOne s = publicEvents copyOne t := by
  have general (entries : List (Val × Nat)) (s t : Cpu) (liveS : s.ms = none) (liveT : t.ms = none)
      (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
      publicEvents (entries.flatMap (fun (off, length) => copyOneWord off length)) s =
        publicEvents (entries.flatMap (fun (off, length) => copyOneWord off length)) t := by
    induction entries generalizing s t with
    | nil => rfl
    | cons site tail ih =>
      obtain ⟨off, width⟩ := site
      simp only [List.flatMap_cons, publicEvents_append, literal_copy_effect s off width liveS,
        literal_copy_effect t off width liveT]
      have a := literal_copy_cursors s off width
      have b := literal_copy_cursors t off width
      have tail := ih _ _ (a.2.2.trans liveS) (b.2.2.trans liveT)
        (congrArg (· + BitVec.ofNat 64 (2 * width)) pc)
        (a.1.trans (src.trans b.1.symm)) (a.2.1.trans (dst.trans b.2.1.symm))
      exact congrArg₂ List.append (public_one_word off width liveS liveT pc src dst) tail
  exact general oneSites s t liveS liveT pc src dst

open X86 Crypto.Baseline
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

theorem block_agrees {m n : Mem} (region : Region) (valid : region.Valid) (size : 32 ≤ region.bytes)
    (agree : ∀ p, region.Contains p → (byteView m).cells p = (byteView n).cells p) :
    readLimbs m region.base = readLimbs n region.base := by
  have one (offset : Nat) (fits : offset + 8 ≤ 32) :
      (byteView m).read64 (region.base + BitVec.ofNat 64 offset) =
        (byteView n).read64 (region.base + BitVec.ofNat 64 offset) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact agree _ (caller_region_contains_offset _ valid _ (by have := i.isLt; omega))
  have zero : (byteView m).read64 region.base = (byteView n).read64 region.base := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using one 0 (by decide)
  simp only [readLimbs, zero, one 8 (by decide), one 16 (by decide), one 24 (by decide)]

theorem copy32_value {m n : Mem} {src dst : Val}
    (effect : byteView n = writeWords (byteView m) dst
      (fun i => (byteView m).read64 (src + BitVec.ofNat 64 (8 * i))) 4) :
    readLimbs n dst = readLimbs m src := by
  have one (i : Fin 4) :
      (byteView n).read64 (dst + BitVec.ofNat 64 (8 * i.val)) = (byteView m).read64 (src + BitVec.ofNat 64 (8 * i.val)) := by
    rw [effect]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := one 0
  have b := one 1
  have c := one 2
  have d := one 3
  have zero : (byteView n).read64 dst = (byteView m).read64 src := by
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using a
  rw [readLimbs, readLimbs, zero, show (byteView n).read64 (dst + 8#64) = _ from b,
    show (byteView n).read64 (dst + 16#64) = _ from c, show (byteView n).read64 (dst + 24#64) = _ from d]
  rfl

theorem copy32_frame {m n : Mem} {src : Val} {dst : Region} (valid : dst.Valid) (size : dst.bytes = 32)
    (effect : byteView n = writeWords (byteView m) dst.base
      (fun i => (byteView m).read64 (src + BitVec.ofNat 64 (8 * i))) 4) :
    ∀ p, ¬dst.Contains p → (byteView n).cells p = (byteView m).cells p := by
  intro p outside
  have delta := caller_outside_delta dst valid p outside
  rw [size] at delta
  rw [effect]
  exact writeWords_outside _ _ _ _ _ delta

end Crypto.Kzg.ShiftVals.X86_64
