FIRRTL version 4.0.0
circuit Blake2sG :
  public module Blake2sG :
    input clock : Clock
    input reset : UInt<1>
    input a : UInt<32>
    input b : UInt<32>
    input c : UInt<32>
    input d : UInt<32>
    input x : UInt<32>
    input y : UInt<32>
    output a_o : UInt<32>
    output b_o : UInt<32>
    output c_o : UInt<32>
    output d_o : UInt<32>

    wire a1 : UInt<32>
    wire d1 : UInt<32>
    wire c1 : UInt<32>
    wire b1 : UInt<32>
    wire a2 : UInt<32>
    wire d2 : UInt<32>
    wire c2 : UInt<32>
    wire b2 : UInt<32>
    connect a1, bits(add(bits(add(a, b), 31, 0), x), 31, 0)
    connect d1, cat(bits(xor(d, a1), 15, 0), bits(xor(d, a1), 31, 16))
    connect c1, bits(add(c, d1), 31, 0)
    connect b1, cat(bits(xor(b, c1), 11, 0), bits(xor(b, c1), 31, 12))
    connect a2, bits(add(bits(add(a1, b1), 31, 0), y), 31, 0)
    connect d2, cat(bits(xor(d1, a2), 7, 0), bits(xor(d1, a2), 31, 8))
    connect c2, bits(add(c1, d2), 31, 0)
    connect b2, cat(bits(xor(b1, c2), 6, 0), bits(xor(b1, c2), 31, 7))
    connect a_o, a2
    connect b_o, b2
    connect c_o, c2
    connect d_o, d2
