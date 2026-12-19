import Proofs.Secp256k1Sign.RISCVSeedRead

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 27000
set_option maxHeartbeats 4500000


namespace SeedWrite

theorem emit_word_grants (s : CPU) (r : Reg) (off : Nat)
    (dst : ∀ i : Fin 8, (Access.write (s.reg 2 + BitVec.ofNat 64 (off + i.val)) .byte).permitted s.mem = true) :
    DataGrants (emitWord r off) s := by
  apply grants_from_initial (m := s.mem) _ (fun _ h => h)
  simp (config := {decide := true}) [emitWord,emitByte,List.range_succ,initialAccesses,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write]
  exact ⟨by simpa [CPU.reg] using dst 0,
    by simpa [CPU.reg] using dst 1,
    by simpa [CPU.reg] using dst 2,
    by simpa [CPU.reg] using dst 3,
    by simpa [CPU.reg] using dst 4,
    by simpa [CPU.reg] using dst 5,
    by simpa [CPU.reg] using dst 6,
    by simpa [CPU.reg] using dst 7⟩

theorem emit_grants (s : CPU)
    (dst : ∀ i : Fin 32, (Access.write (s.reg 2 + BitVec.ofNat 64 (153 + i.val)) .byte).permitted s.mem = true) :
    DataGrants emit s := by
  have atWord (ops : List Op) (kept : (runOps ops s).reg 2 = s.reg 2) (r : Reg) (n : Nat)
      (lo : 153 ≤ n) (hi : n ≤ 177) : DataGrants (emitWord r n) (runOps ops s) := by
    apply emit_word_grants
    intro i
    rw [kept]
    apply still_permitted
    have e : n + i.val = 153 + (n - 153 + i.val) := by omega
    rw [e]
    exact dst ⟨_,by have := i.isLt; omega⟩
  have keeps (t : CPU) (r : Reg) (n : Nat) (h : r ≠ 31#5) :
      (runOps (emitWord r n) t).reg 2 = t.reg 2 :=
    (emit_word_effect t r n h).2.2 _ (by decide)
  simp only [emit,dataGrants_append]
  refine ⟨⟨⟨atWord [] rfl 17 153 (by decide) (by decide),?_⟩,?_⟩,?_⟩
  all_goals apply atWord
  all_goals first | decide | simp (disch := decide) only [run_append,keeps]


end SeedWrite

variable {base : Addr} {s t : CPU}

structure SeedWrites (s : CPU) : Prop where
  dword : ∀ n : Nat, n % 8 = 0 → n + 8 ≤ 1000 →
    (Access.write (s.reg 2 + BitVec.ofNat 64 n) .double).permitted s.mem = true
  byte : ∀ n : Nat, n < 1000 →
    (Access.write (s.reg 2 + BitVec.ofNat 64 n) .byte).permitted s.mem = true

theorem SeedRead.writes (h : SeedRead base s) : SeedWrites s := by
  have w := h.context.scalar.point.mul.window
  constructor
  · intro n al fit
    have p := (w.permit (w.toSpace.slot n 8 fit)).2
    have ok := PointAdd.RISCV64.write64_granted _ _ p (w.toSpace.slot_align _ _ al) 0 (by decide) (Nat.le_refl 8)
    simpa only [slotAt,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using ok
  · intro n fit
    have inside := (w.toSpace.slot 0 1000 (Nat.le_refl 1000)).2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ (w.toSpace.slot 0 1000 (Nat.le_refl 1000)).1 n fit)
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,slotAt] using w.output _ inside

theorem SeedWrites.block (h : SeedWrites s) (off : Nat) (al : off % 8 = 0)
    (fit : off + 32 ≤ 1000) : StoreAccess s (BitVec.ofNat 64 off) := by
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.dword _ (by omega) (by omega)

theorem SeedWrites.next (h : SeedWrites s) (ops : List Op) (stack : (runOps ops s).reg 2 = s.reg 2) :
    SeedWrites (runOps ops s) := by
  constructor
  · intro n al fit
    rw [stack]; exact still_permitted _ _ _ (h.dword n al fit)
  · intro n fit
    rw [stack]; exact still_permitted _ _ _ (h.byte n fit)

theorem one_grants (h : SeedWrites s) : DataGrants storeOne s := by
  apply grants_from_initial (m := s.mem) _ (fun _ h => h)
  simp (config := {decide := true}) [storeOne,initialAccesses,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,BitVec.add_assoc]
  exact ⟨h.dword 936 (by decide) (by decide),
    h.dword 944 (by decide) (by decide),
    h.dword 952 (by decide) (by decide),
    h.dword 960 (by decide) (by decide)⟩

theorem header_grants (h : SeedWrites s) : DataGrants initHeader s := by
  apply grants_from_initial (m := s.mem) _ (fun _ h => h)
  simp (config := {decide := true}) [initHeader,initialAccesses,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,BitVec.add_assoc]
  exact ⟨by simpa [CPU.reg] using h.dword 0 (by decide) (by decide),
    h.dword 8 (by decide) (by decide),
    h.dword 16 (by decide) (by decide),
    h.dword 24 (by decide) (by decide),
    h.dword 32 (by decide) (by decide),
    h.dword 40 (by decide) (by decide),
    h.dword 48 (by decide) (by decide),
    h.dword 64 (by decide) (by decide),
    h.dword 72 (by decide) (by decide),
    h.dword 88 (by decide) (by decide),
    h.dword 96 (by decide) (by decide),
    h.dword 104 (by decide) (by decide),
    h.dword 112 (by decide) (by decide)⟩

theorem literal_grants (j : Literal) (h : SeedWrites s) (read : Readable s.mem (literalPtr s j)) :
    DataGrants (loadLiteral j) s := by
  have wr := h.block j.dst (by cases j <;> decide) (by cases j <;> decide)
  apply grants_from_initial (m := s.mem) _ (fun _ h => h)
  have r0 := read 0
  have w0 := wr 0
  have r1 := read 1
  have w1 := wr 1
  have r2 := read 2
  have w2 := wr 2
  have r3 := read 3
  have w3 := wr 3
  cases j <;> simp (config := {decide := true}) [loadLiteral,literalPtr,literalBase,Literal.delta,
    Literal.slot,Literal.src,Literal.dst,initialAccesses,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,BitVec.add_assoc] at r0 w0 r1 w1 r2 w2 r3 w3 ⊢
  all_goals exact ⟨r0,w0,r1,w1,r2,w2,r3,w3⟩

end Crypto.Secp256k1.Sign.RISCV64
