// A sample JavaScript/TypeScript payload for benchmarking
const x = 42;
let y = "hello";
var z = 'world';

function add(a, b) {
    return a + b;
}

function fib(n) {
    if (n <= 1) {
        return n;
    }
    return fib(n - 1) + fib(n - 2);
}

function process(items) {
    let i = 0;
    let sum = 0;
    while (i < 100) {
        sum = sum + fib(5);
        i = i + 1;
    }
    return sum;
}

const result = process(10);
