import Proofs.X25519.X86FinalProduct
import Proofs.X25519.X86Loop

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (loaded CodeAuthority)
open Crypto.X25519.Invert.X86_64 (CodeState CodeRights TableRights exponentAddress)
open Crypto.ARM64.Imported (read8_of_cell write64_cells_outside)
open Crypto.X86_64 (byteView byteView_read byteView_write64)

def ReadOnlyFrame (a : Authority) (s out : Cpu) : Prop :=
  ∀ p, ¬a.writable p → out.mem.read p = s.mem.read p

theorem readonly_round {base : Val} {a : Authority} {scalar : Nat} {i : Fin 255}
    {previous : Bool} {s out : Cpu} (round : RoundRun base a s out scalar i previous)
    (start : WorkReady base a s) : ReadOnlyFrame a s out := by
  intro p held
  have outside : ¬(callStackArea (s.regs.get .rsp)).Contains p :=
    fun inside => held (start.stack.both p inside).2.2
  obtain ⟨slots, scratch⟩ := outside_stack_fields start.stack outside
  exact read8_of_cell _ (round.cells p slots scratch)

theorem readonly_loop {base : Val} {a : Authority} {scalar n : Nat} {previous last : Bool}
    {s out : Cpu} (loop : LoopRun base a scalar n previous s last out) (start : WorkReady base a s) :
    ReadOnlyFrame a s out := by
  induction loop with
  | last round => exact readonly_round round start
  | more _ first _ rest =>
    have before := readonly_round first start
    have after := rest first.ready
    exact fun p held => (after p held).trans (before p held)

theorem readonly_call {base : Val} {a : Authority} {i : Fin 24} {s : Cpu}
    (effect : CallEffect base i s) (ready : WorkReady base a s) :
    ReadOnlyFrame a s (called i s) := by
  intro p held
  have outside : ¬(callStackArea (s.regs.get .rsp)).Contains p :=
    fun inside => held (ready.stack.both p inside).2.2
  have link := callOutside _ p (outside_stack_fields ready.stack outside).2
  rw [effect.memory, ← byteView_read, ← byteView_read, byteView_write64]
  exact read8_of_cell _ (write64_cells_outside _ _ _ _ link)

theorem readonly_pair {base : Val} {a : Authority} {i j : Fin 24} {swap : Bool} {s out : Cpu}
    (pair : SwapPair base a i j swap s out) (ready : WorkReady base a s) : ReadOnlyFrame a s out := by
  intro p held
  have outside : ¬(callStackArea (s.regs.get .rsp)).Contains p :=
    fun inside => held (ready.stack.both p inside).2.2
  obtain ⟨slots, scratch⟩ := outside_stack_fields ready.stack outside
  exact read8_of_cell _ (pair.cells p slots scratch)

theorem inverse_images_of_readonly {base : Val} {a : Authority} {s out : Cpu}
    (keeps : ReadOnlyFrame a s out) (before : CodeState (inverseBase base) s)
    (code : CodeRights (inverseBase base) a) (table : TableRights (inverseBase base) a) :
    CodeState (inverseBase base) out := by
  have load {address : Val} {bytes : List (Array UInt8)}
      (old : loaded bytes address s) (grants : CodeAuthority bytes address a) :
      loaded bytes address out := by
    intro j hj
    have h := keeps _ (grants.separate _ (grants.code j hj).2)
    exact (congrArg UInt8.ofBitVec h).trans (old j hj)
  exact ⟨load before.caller code.caller, load before.callee code.multiply,
    ⟨fun j hj => (keeps _ (table.readOnly j hj)).trans (before.table.bytes j hj)⟩⟩

end Crypto.X25519.Ladder.X86_64
