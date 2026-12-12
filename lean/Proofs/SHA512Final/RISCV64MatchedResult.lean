import Proofs.SHA512Final.RISCV64Equal

namespace Crypto.SHA512Final.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)

private theorem final_serial {base s input} {scope : BorrowScope} (entry : DigestEntry base s input)
    (rights : ScopedPermissions scope s.mem) (chain : ChainLoaded s input) (tail : TailLoaded s input)
    (returnEven : (s.reg 1#5).toNat % 2 = 0) :
    SerialResult s (done s input) input :=
  ⟨final_abi entry scope rights returnEven, final_bytes entry scope rights chain tail,
    final_chain entry scope rights chain tail, final_count entry scope rights, final_buffer entry scope rights tail⟩

theorem final_serial_outcome {base s input} {scope : BorrowScope} (entry : DigestEntry base s input)
    (rights : ScopedPermissions scope s.mem) (chain : ChainLoaded s input) (tail : TailLoaded s input)
    (returnEven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ events, BorrowedSailTrace scope.protected s events (done s input) ∧ SerialResult s (done s input) input := by
  obtain ⟨events, path⟩ := final_replays entry scope rights
  exact ⟨events, path, final_serial entry rights chain tail returnEven⟩

theorem final_serial_matched {base s t x y} {a b : BorrowScope}
    (left : DigestEntry base s x) (right : DigestEntry base t y)
    (ra : ScopedPermissions a s.mem) (rb : ScopedPermissions b t.mem) (pub : PublicEntry s t x y)
    (chainS : ChainLoaded s x) (chainT : ChainLoaded t y)
    (tailS : TailLoaded s x) (tailT : TailLoaded t y)
    (returnS : (s.reg 1#5).toNat % 2 = 0) (returnT : (t.reg 1#5).toNat % 2 = 0) :
    ∃ events, BorrowedSailTrace a.protected s events (done s x) ∧ BorrowedSailTrace b.protected t events (done t y) ∧
      SerialResult s (done s x) x ∧ SerialResult t (done t y) y ∧ events.length ≤ 40500 := by
  obtain ⟨events, ls, lt, bound⟩ := final_matched left right ra rb pub
  exact ⟨events, ls, lt, final_serial left ra chainS tailS returnS, final_serial right rb chainT tailT returnT, bound⟩

end Crypto.SHA512Final.RISCV64
