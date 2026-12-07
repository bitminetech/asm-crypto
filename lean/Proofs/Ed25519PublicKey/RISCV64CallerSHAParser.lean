import Proofs.Ed25519PublicKey.RISCV64SHABlockEntryAdmission
import Proofs.Ed25519PublicKey.RISCV64SHAParserAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure CallerSHAParse (compressor : CPU) where
  prelude : SHACompressorOpen compressor
  memory : SHAParserMemory compressor.pc (blockInside compressor)

set_option maxRecDepth 8192 in
theorem publicKeySHA_parserMemory {s opened : CPU} (entry : CallerSHACompressorEntry s opened)
    (caller : PublicKeyEntryMemory s) (pcAligned : s.pc.toNat % 8 = 0)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (block : Block) (input : OneBlockInput (seedCompressorEntry opened) block) :
    CallerSHAParse (seedCompressorEntry opened) := by
  let start := seedCompressorEntry opened
  let parser := blockInside start
  let frame := s.reg 2#5 - 1664#64
  have initial := publicKeySHA_compressorSaveMemory entry caller pcAligned
  have native := seedCompressorOpen_fromMemory start initial input.one
  have view := blockInside_view start block input
  have core := blockInside_ready start block input
  have dest : parser.reg 25#5 = frame := view.2.2.2.2.2.2.1.trans entry.frame
  have source : parser.reg 11#5 = frame + BitVec.ofNat 64 936 := view.2.2.2.2.1.trans entry.input
  have cursor : parser.pc = start.pc + BitVec.ofNat 64 64 := view.1
  have aligned : frame.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have same := caller.stackAligned
    omega
  have saved (p : Addr) (n : Nat) :=
    execute_grants (wideEnter 640) start p n
  have readable (p : Addr) (grant : s.mem.canRead p 1 = true) : parser.mem.canRead p 1 = true := by
    rw [show parser.mem = _ from view.2.1]
    exact (saved p 1).2 (entry.readable p 1 grant)
  have written (p : Addr) (grant : s.mem.canWrite p 1 = true) : parser.mem.canWrite p 1 = true := by
    rw [show parser.mem = _ from view.2.1]
    change (execute (wideEnter 640) start).mem.canWrite p 1 = true
    rw [(saved p 1).1]
    change start.mem.allPerm (fun p => p.w && !p.x) p 1 = true
    rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm entry.permissions]
    exact grant
  refine ⟨native, ⟨native.text, cursor, ?_, core.counter, core.layout, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [cursor]
    exact forwardEven start.pc 64 initial.even (by decide)
  · rw [dest]
    exact aligned
  · rw [source]
    exact caller.stackRAM.offset (k := 936) (size := 128) (by decide) (by decide)
  · rw [dest]
    simpa only [BitVec.add_zero] using caller.stackRAM.offset (k := 0) (size := 128) (by decide) (by decide)
  · intro j fit
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readable _ (stackRead _ (by omega))
  · intro j fit
    rw [dest]
    apply written
    simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, frame] using
      (allPerm_true_iff _ _ _ _).mp caller.stackWrite j (by omega)

end Crypto.Ed25519.PublicKey.RISCV64
