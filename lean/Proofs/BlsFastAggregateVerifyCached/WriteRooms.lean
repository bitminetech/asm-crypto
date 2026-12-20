import Proofs.BlsFastAggregateVerifyCached.Write
import Proofs.BlsKeyCacheFill.Temporary

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsKeyCacheFill (Request Buffers key_buffers point_buffers)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Bls.Signatures (DST)

structure WriteRooms (r : Request) (i : Nat) (k : Stack) : Prop where
  key : Buffers ((r.slot i).base+8#64) (r.input i).base 6
  point : Buffers ((r.slot i).base+56#64) (temporary k).base 12

theorem Space.writes {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
    {i : Nat} (v : Space l k msg dst) (h : l.table.reads i) : WriteRooms (l.table.single i) i k :=
  ⟨key_buffers (v.valid.table.single h) ((Table.active h.2).mpr rfl),
    point_buffers (v.valid.table.single h) ((Table.active h.2).mpr rfl) (v.apart h) v.temp_xy.1 v.temp_xy.2⟩

#print axioms Space.writes

end Crypto.BlsFastAggregateVerifyCached
